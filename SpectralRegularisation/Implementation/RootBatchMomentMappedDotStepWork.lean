module

public import SpectralRegularisation.Implementation.RootBatchMomentMappedDotRowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLAPolynomialDegree
def advanceMappedDot : List Assignment := [.literal 185389 1,.add 185359 185359 185389]
def mappedDotStep := sequenceProgram mappedDotRow (program advanceMappedDot)
theorem mapped_dot_step (a : MachineState) (pc : a.pc=0) (label pos : ℕ)
    (labelWord : a.memory (a.indices 185350+a.indices 185359)=(label:ℝ))
    (mapWord : a.memory (a.indices 185355+label)=(pos:ℝ))
    (apart : a.indices 185357+2≤a.indices 185358) :
    ∃ t f,execute mappedDotStep t a=some f ∧ Halted mappedDotStep f ∧
      t≤63+11*Nat.clog 2 (label+1)+11*Nat.clog 2 (pos+1) ∧
      f.indices 185359=a.indices 185359+1 ∧
      readComplex f.memory (mappedDotLeftAddress a) 0=star (readComplex a.memory (mappedDotFeatureAddress a) 0) ∧
      readComplex f.memory (mappedDotRightAddress a) 0=readComplex a.memory (a.indices 185356+2*pos) 0 ∧
      (∀ x,x≠mappedDotLeftAddress a → x≠mappedDotLeftAddress a+1 →
        x≠mappedDotRightAddress a → x≠mappedDotRightAddress a+1 → f.memory x=a.memory x) ∧
      (∀ k,185350≤k → k≠185359 → k≠185389 → k<185360 ∨ 185373≤k → f.indices k=a.indices k) ∧
      (∀ k,185385≤k → f.registers k=a.registers k) ∧ f.indices 31=a.indices 31 := by
  obtain ⟨u,b,ex,hb,cost,left,right,mem,ix,re⟩ := mapped_dot_row a pc label pos labelWord mapWord apart
  let c := {b with pc:=0}
  obtain ⟨advance,ha,_⟩ := program_correct advanceMappedDot c rfl
  let f := relocateState mappedDotRow.length (run advanceMappedDot c)
  have fm : f.memory=b.memory := run_memory _ _
  have fi (k : ℕ) (h1 : k≠185359) (h2 : k≠185389) : f.indices k=b.indices k := by
    simp [f,c,relocateState,advanceMappedDot,run,applyAssignment,destination,value,h1,h2]
  have counter : f.indices 185359=a.indices 185359+1 := by
    have before := ix 185359 (by decide) (Or.inl (by decide))
    simp [f,c,relocateState,advanceMappedDot,run,applyAssignment,destination,value,before]
  have top : b.indices 31=a.indices 31 := by
    apply execute_keeps_index _ _ _ _ _ _ ex
    unfold programKeepsIndex
    decide +kernel
  refine ⟨u+1+2,f,execute_sequence _ _ _ _ _ _ _ ex hb advance,halted_sequence _ _ _ ha,
    by omega,counter,?_,?_,?_,?_,?_,(fi _ (by decide) (by decide)).trans top⟩
  · simpa only [fm] using left
  · simpa only [fm] using right
  · intro x h1 h2 h3 h4;exact (congrFun fm x).trans (mem x h1 h2 h3 h4)
  · intro k hk h1 h2 outside;exact (fi k h1 h2).trans (ix k hk outside)
  · intro k hk;exact (congrFun (run_reals advanceMappedDot c) k).trans (re k hk)
#print axioms mapped_dot_step
end NLARootBatch.MomentConstruction
end
