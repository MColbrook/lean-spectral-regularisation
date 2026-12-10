module

public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryThreeCallsWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! The three FFT products run consecutively in one fixed program. The
previous product is the live right-hand side of the next call. All setup
instructions and the three control transfers contribute to the bound. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralAuxiliaryLayout
open Matrix DeterministicSpectralRegularisation NLARootGeneralAuxiliaryProduct NLAUniformMatrixScheduler
  NLAFFTClientCauchyDenseCanonicalData NLAStructuredCorrection NLAAuxiliaryCauchyNodes
  NLAFFTClientStoredCandidatePrefix NLAFFTClientStoredCandidateMatrixPrefix NLARootGeneralCandidate
  NLAFFTClientCauchyDenseTailData

def productSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program :=
  [callProgram upperPorts scheme,callProgram middlePorts scheme,callProgram lowerPorts scheme]
def productSize {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) := programSize (productSources scheme)
def productProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (productSources scheme) 0 (productSize scheme)++[.halt]
def productClock (q R : ℕ) (g : Layout) :=
  wholeClock 32 q R g.n 1 g.n g.coordinates+wholeClock 32 q R g.n g.r g.n g.auxiliary+
    wholeClock 32 q R g.n 1 g.n g.endPtr+39

theorem program_products {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    {g : Layout} {l z : Fin g.n → ℂ} {Q : Matrix (Fin g.n) (Fin g.r) ℂ}
    {G : Matrix (Fin g.r) (Fin g.n) ℂ} (s : MachineState) (pc : s.pc=0)
    (book : Book g s) (live : Live g) (words : Words g l z Q G s) (guards : Guards l z) :
    ∃ ticks f,execute (productProgram scheme) ticks s=some f ∧ Halted (productProgram scheme) f ∧
      ticks ≤ productClock q R g ∧ Book g f ∧ Prefix g.cauchy s f ∧
      (∀ i, 51000 ≤ i → f.indices i=s.indices i) ∧ (∀ i, 32 ≤ i → f.registers i=s.registers i) ∧
      rawMatrix f.memory g.cauchy g.n g.n=cauchyArray z (shiftedNodes 12) ∧
      rawMatrix f.memory g.coordinates g.n g.n=coordinates l z Q G*cauchyArray z (shiftedNodes 12) ∧
      rawMatrix f.memory g.auxiliary g.n g.n=
        cauchyArray (shiftedNodes 8) l*coordinates l z Q G*cauchyArray z (shiftedNodes 12) := by
  obtain ⟨t,a,ha,upper⟩:=upper_call scheme hq s pc book live words guards
  have p1 : Prefix g.cauchy s a := by
    intro x hx
    exact ha.memory x (by dsimp [Layout.coordinates];omega) (Or.inl hx)
  let a0:={a with pc:=0}
  have p1' : Prefix g.cauchy s a0 := p1
  have ba : Book g a0 := book.transfer (fun i hi=>ha.indices i (by omega))
  obtain ⟨u,b,hb,middle⟩:=middle_call scheme hq a0 rfl ba live (words.transfer live p1') guards upper
  have p2 : Prefix g.coordinates a0 b := by
    intro x hx
    exact hb.memory x (by dsimp [Layout.auxiliary];omega) (Or.inl hx)
  let b0:={b with pc:=0}
  have p12 : Prefix g.cauchy s b0 := by
    intro x hx
    exact (p2 x (by dsimp [Layout.coordinates];omega)).trans (p1 x hx)
  have bb : Book g b0 := ba.transfer (fun i hi=>hb.indices i (by omega))
  obtain ⟨v,c,hc,lower⟩:=lower_call scheme hq b0 rfl bb live (words.transfer live p12) guards middle
  have p3 : Prefix g.auxiliary b0 c := by
    intro x hx
    exact hc.memory x (by dsimp [Layout.endPtr];omega) (Or.inl hx)
  let ticks:=t+1+(u+1+(v+1+0))
  have start : {s with pc:=0}=s := by rw [←pc]
  have trace : ChainExecution (productSources scheme) s ticks c :=
    .cons _ _ s a c t _ (start.symm ▸ ha.execution) ha.halted
      (.cons _ _ a b c u _ hb.execution hb.halted (.cons _ [] b c c v 0 hc.execution hc.halted (.nil c)))
  have run:=NLARootChargedChainEndpoint.chain_executes (productSources scheme) (productSize scheme)
    (by simp [productSources]) s c ticks pc trace
  let f:={c with pc:=productSize scheme}
  have finalPC : Halted (productProgram scheme) f := by
    have stop:=instruction_at_prefix (chainCode (productSources scheme) 0 (productSize scheme)) [] .halt
    rw [chainCode_length] at stop
    simpa only [Halted,productProgram,f,productSize,programSize] using stop
  have idx (i : ℕ) (hi : 51000 ≤ i) : f.indices i=s.indices i :=
    (hc.indices i hi).trans ((hb.indices i hi).trans (ha.indices i hi))
  have row1 : rawMatrix b.memory g.cauchy g.n g.n=cauchyArray z (shiftedNodes 12) :=
    (rawMatrix_prefix _ _ _ _ _ _ p2 (by rfl)).trans upper
  refine ⟨ticks,f,run,finalPC,?_,book.transfer (fun i hi=>idx i (by omega)),?_,idx,?_,?_,?_,lower⟩
  · have ht:=ha.clock;have hu:=hb.clock;have hv:=hc.clock
    dsimp only [ticks,productClock]
    omega
  · intro x hx
    exact (p3 x (by dsimp [Layout.auxiliary,Layout.coordinates];omega)).trans (p12 x hx)
  · intro i hi
    exact (hc.reals i hi).trans ((hb.reals i hi).trans (ha.reals i hi))
  · exact (rawMatrix_prefix _ _ _ _ _ _ p3 (by dsimp [Layout.auxiliary,Layout.coordinates];omega)).trans row1
  · exact (rawMatrix_prefix _ _ _ _ _ _ p3 (by rfl)).trans middle

end NLARootGeneralAuxiliaryLayout
end
