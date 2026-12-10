module

public import SpectralRegularisation.Implementation.RootGeneralGeneratorSetupWork
public import SpectralRegularisation.Implementation.RootGeneralGeneratorLeftRunWork
public import SpectralRegularisation.Implementation.RootGeneralGeneratorRightRunWork
public import SpectralRegularisation.Implementation.RootGeneralGeneratorAssemblyWork

@[expose] public section

/-! One fixed program returns both displacement-generator tables and leaves
the previously transformed matrix live. Its inputs are precisely the thin
factors, node tables and dense products of the preceding transform. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLARootGeneralAuxiliaryLayout
  NLARootGeneralAuxiliaryProduct NLAFFTClientCauchyDenseCanonicalData NLAStructuredCorrection
  NLAAuxiliaryCauchyNodes NLARootGeneralCandidate NLAFFTClientStoredCandidatePrefix

def kernels {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [setupProgram,leftProgram scheme,rightProgram scheme,assemblyProgram]
def generatorProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (kernels scheme) 0 (programSize (kernels scheme))++[.halt]
def generatorClock (q R : ℕ) (g : Layout) :=
  18+leftClock q R g+rightClock q R g+assemblyClock g

theorem generators {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    {g : Layout} {l z : Fin g.n → ℂ} {Q : Matrix (Fin g.n) (Fin g.r) ℂ}
    {G : Matrix (Fin g.r) (Fin g.n) ℂ} (s : MachineState) (pc : s.pc=0)
    (book : Book g s) (hn : 1 ≤ g.n) (live : Live g) (w : Words g l z Q G s) (gu : Guards l z)
    (upper : rawMatrix s.memory g.cauchy g.n g.n=cauchyArray z (shiftedNodes 12))
    (middle : rawMatrix s.memory g.coordinates g.n g.n=coordinates l z Q G*cauchyArray z (shiftedNodes 12)) :
    let Y:=coordinates l z Q G
    let L:=cauchyArray (shiftedNodes 8) l
    let U:=cauchyArray z (shiftedNodes 12)
    ∃ t f,execute (generatorProgram scheme) t s=some f ∧ Halted (generatorProgram scheme) f ∧
      t ≤ generatorClock q R g ∧ PackBook g f ∧ Prefix g.endPtr s f ∧
      (∀ i, 129000 ≤ i → f.indices i=s.indices i) ∧ (∀ i, 32 ≤ i → f.registers i=s.registers i) ∧
      rawMatrix f.memory (leftOutput g) g.n (g.r+2)=auxiliaryLeft L Y Q ∧
      rawMatrix f.memory g.rightTop (g.r+2) g.n=auxiliaryRight Y U G := by
  dsimp only
  obtain ⟨a,ea,ha,ba,ma,ia,ra⟩:=setup s pc book
  let a0:={a with pc:=0}
  have wa : Words g l z Q G a0 := by
    have am : a0.memory=s.memory := ma
    constructor <;> rw [am]
    · exact w.lambda
    · exact w.query
    · exact w.leftNodes
    · exact w.rightNodes
    · exact w.columnOnes
    · exact w.rowOnes
    · exact w.negative
    · exact w.generator
    · exact w.identity
  have aBook : PackBook g a0:=ba.transfer (fun _ _=>rfl)
  obtain ⟨tb,b,hb,lb,mb⟩:=left_run scheme hq a0 rfl aBook.toThinBook live wa gu
  let b0:={b with pc:=0}
  have bb : PackBook g b0:=aBook.transfer hb.indices
  have cutoff : g.cauchy ≤ g.endPtr := by dsimp [Layout.endPtr,Layout.auxiliary,Layout.coordinates];omega
  have wb:=carry_words hb wa live cutoff
  have ua : rawMatrix a0.memory g.cauchy g.n g.n=cauchyArray z (shiftedNodes 12) := by
    change rawMatrix a.memory g.cauchy g.n g.n=_;rw [ma];exact upper
  have ya : rawMatrix a0.memory g.coordinates g.n g.n=coordinates l z Q G*cauchyArray z (shiftedNodes 12) := by
    change rawMatrix a.memory g.coordinates g.n g.n=_;rw [ma];exact middle
  have ub:= (carry_matrix hb (ptr:=g.cauchy) (r:=g.n) (c:=g.n)
    (by dsimp [Layout.endPtr,Layout.auxiliary,Layout.coordinates];omega)).trans ua
  have yb:= (carry_matrix hb (ptr:=g.coordinates) (r:=g.n) (c:=g.n)
    (by dsimp [Layout.endPtr,Layout.auxiliary];omega)).trans ya
  obtain ⟨tc,c,hc,right⟩:=right_run scheme hq b0 rfl bb.toThinBook live wb _ _ ub yb
  let c0:={c with pc:=0}
  have bc : PackBook g c0:=bb.transfer hc.indices
  have lsc:= (carry_matrix hc (ptr:=g.leftSum) (r:=g.n) (c:=1)
    (by simp [Layout.rightTop,Layout.leftBlock])).trans lb
  have lbc:= (carry_matrix hc (ptr:=g.leftBlock) (r:=g.n) (c:=g.r) (by rfl)).trans mb
  obtain ⟨td,d,hd,left⟩:=assembly_run c0 rfl bc hn _ _ _ lbc lsc
  have rLive : g.rightTop+2*(g.r+2)*g.n ≤ g.rightEnd := by
    dsimp [Layout.rightEnd,Layout.rightBottom,Layout.rightBlock]
    nlinarith
  have rightD:=(carry_matrix hd rLive).trans right
  have bound : g.endPtr ≤ g.rightTop := by
    dsimp [Layout.rightTop,Layout.leftBlock,Layout.leftSum];omega
  have bound' : g.rightTop ≤ g.rightEnd := by
    dsimp [Layout.rightEnd,Layout.rightBottom,Layout.rightBlock];omega
  let ticks:=14+1+(tb+1+(tc+1+(td+1+0)))
  have st : {s with pc:=0}=s := by rw [←pc]
  have trace : ChainExecution (kernels scheme) s ticks d :=
    .cons _ _ s a d 14 _ (st.symm ▸ ea) ha
      (.cons _ _ a b d tb _ hb.execution hb.halted (.cons _ _ b c d tc _ hc.execution hc.halted
        (.cons _ [] c d d td 0 hd.execution hd.halted (.nil d))))
  have run:=NLARootChargedChainEndpoint.chain_executes (kernels scheme) (programSize (kernels scheme))
    (by simp [kernels]) s d ticks pc trace
  let f:={d with pc:=programSize (kernels scheme)}
  have halt : Halted (generatorProgram scheme) f := by
    have stop:=instruction_at_prefix (chainCode (kernels scheme) 0 (programSize (kernels scheme))) [] .halt
    rw [chainCode_length] at stop
    simpa only [Halted,generatorProgram,f,programSize] using stop
  have bf : PackBook g f:=bc.transfer hd.indices
  refine ⟨ticks,f,run,halt,?_,bf,?_,?_,?_,left,rightD⟩
  · have bl:=hb.clock;have br:=hc.clock;have be:=hd.clock
    dsimp only [ticks,generatorClock];omega
  · intro x hx
    exact (hd.memory x (hx.trans_le (bound.trans bound'))).trans
      ((hc.memory x (hx.trans_le bound)).trans ((hb.memory x hx).trans (congrFun ma x)))
  · intro i hi
    have hi' : 128000 ≤ i := by omega
    exact (hd.indices i hi').trans ((hc.indices i hi').trans ((hb.indices i hi').trans (ia i hi)))
  · intro i hi
    exact (hd.reals i hi).trans ((hc.reals i hi).trans ((hb.reals i hi).trans (congrFun ra i)))

end NLARootGeneralGenerator
end
