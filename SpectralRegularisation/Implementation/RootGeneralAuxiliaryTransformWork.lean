module

public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryPrepareWork
public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryProductsWork
public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryLayoutInitWork

@[expose] public section

/-! From the cached candidate addresses and the original thin arrays, one
fixed program allocates the tables, constructs them and computes L*Y*U.
All intermediate equalities are conclusions about the executed program. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralAuxiliaryLayout
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLANaturalIndexCode
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientStoredCandidatePrefix
  NLAAuxiliaryCauchyNodes NLAStructuredCorrection NLARootGeneralCandidate

def transformSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [NLANaturalIndexCode.program initCode,prepareProgram,productProgram scheme]
def transformSize {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) := programSize (transformSources scheme)
def transformProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (transformSources scheme) 0 (transformSize scheme)++[.halt]

theorem compute_transform {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (s : MachineState) (pc : s.pc=0) {g : Layout} (layout : memoryLayout s=g)
    {l z : Fin g.n → ℂ} {Q : Matrix (Fin g.n) (Fin g.r) ℂ} {G : Matrix (Fin g.r) (Fin g.n) ℂ}
    (live : Live g) (raw : Raw g l z Q G s) (guards : Guards l z) :
    ∃ ticks f,execute (transformProgram scheme) ticks s=some f ∧ Halted (transformProgram scheme) f ∧
      ticks ≤ 25+prepareClock g.n g.r+productClock q R g ∧
      Book g f ∧ Prefix g.front s f ∧ Words g l z Q G f ∧
      rawMatrix f.memory g.cauchy g.n g.n=cauchyArray z (shiftedNodes 12) ∧
      rawMatrix f.memory g.coordinates g.n g.n=coordinates l z Q G*cauchyArray z (shiftedNodes 12) ∧
      rawMatrix f.memory g.auxiliary g.n g.n=
        cauchyArray (shiftedNodes 8) l*coordinates l z Q G*cauchyArray z (shiftedNodes 12) := by
  obtain ⟨b,eb,hb,bb,mem,_,_⟩:=layout_start s pc
  rw [layout] at bb
  let b0:={b with pc:=0}
  have mem0 : b0.memory=s.memory := mem
  have rawB : Raw g l z Q G b0 := by
    constructor <;> rw [mem0]
    · exact raw.lambda
    · exact raw.query
    · exact raw.qptr
    · exact raw.gen
  have bookB : Book g b0 := bb.transfer (fun _ _=>rfl)
  obtain ⟨u,c,ec,hc,cu,wc,bc,pm,_,_⟩:=prepare_tables b0 rfl bookB live rawB
  let c0:={c with pc:=0}
  have wc0 : Words g l z Q G c0 := wc.transfer live (fun _ _=>rfl)
  obtain ⟨v,d,ed,hd,cv,bd,pd,_,_,upper,middle,lower⟩:=program_products scheme hq c0 rfl
    (bc.transfer (fun _ _=>rfl)) live wc0 guards
  have wd:=wc0.transfer live pd
  let ticks:=22+1+(u+1+(v+1+0))
  have st : {s with pc:=0}=s := by rw [←pc]
  have trace : ChainExecution (transformSources scheme) s ticks d :=
    .cons _ _ s b d 22 _ (st.symm ▸ eb) hb (.cons _ _ b c d u _ ec hc
      (.cons _ [] c d d v 0 ed hd (.nil d)))
  have run:=NLARootChargedChainEndpoint.chain_executes (transformSources scheme) (transformSize scheme)
    (by simp [transformSources]) s d ticks pc trace
  let f:={d with pc:=transformSize scheme}
  have halt : Halted (transformProgram scheme) f := by
    have stop:=instruction_at_prefix (chainCode (transformSources scheme) 0 (transformSize scheme)) [] .halt
    rw [chainCode_length] at stop
    simpa only [Halted,transformProgram,f,transformSize,programSize] using stop
  refine ⟨ticks,f,run,halt,?_,bd.transfer (fun _ _=>rfl),?_,wd.transfer live (fun _ _=>rfl),
    upper,middle,lower⟩
  · dsimp only [ticks];omega
  · intro x hx
    have before : x < g.cauchy := by
      dsimp [Layout.cauchy,Layout.spare,Layout.identity,Layout.negative,Layout.ones,Layout.right]
      omega
    exact (pd x before).trans ((pm x hx).trans (congrFun mem0 x))

end NLARootGeneralAuxiliaryLayout
end
