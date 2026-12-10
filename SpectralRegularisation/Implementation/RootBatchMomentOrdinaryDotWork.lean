module

public import SpectralRegularisation.Implementation.OrdinaryComplexDotExecutionWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAPolynomialDegree
open NLAOrdinaryComplexDotProgram NLAOrdinaryComplexDotInvariant NLAOrdinaryComplexDotExecution
def scaleMomentDot : Program := [.literal 185330 8 1,.read 185331 17 2,.read 185332 185325 3,
  .mul 185331 185331 185330 4,.mul 185332 185332 185330 5,
  .write 17 185331 6,.write 185325 185332 7,.halt]
def afterScaleMomentDot (a : MachineState) : MachineState :=
  {a with
    pc:=7,
    registers:=(Function.update (Function.update (Function.update a.registers 185330 8)
      185331 (a.memory (a.indices 17)*8)) 185332 (a.memory (a.indices 185325)*8)),
    memory:=(Function.update (Function.update a.memory (a.indices 17) (a.memory (a.indices 17)*8))
      (a.indices 185325) (a.memory (a.indices 185325)*8))}
def materializedMomentDot := sequenceProgram dotProgram scaleMomentDot
theorem scale_moment_dot (a : MachineState) (pc : a.pc=0) :
    execute scaleMomentDot 7 a=some (afterScaleMomentDot a) ∧ Halted scaleMomentDot (afterScaleMomentDot a) := by
  constructor
  · simp [execute,step,scaleMomentDot,afterScaleMomentDot,pc]
    funext k
    by_cases h1 : k=185331 <;> by_cases h2 : k=185332 <;> simp_all
  · rfl
/-- Reuse the ordinary complex dot on a paid conjugate and support gather. -/
theorem materialized_moment_dot (a : MachineState) (pc : a.pc=0) (n : ℕ)
    (u v : ℕ→ℂ) (count : a.indices 0=n) (stride : a.indices 1=1)
    (adjacent : a.indices 185325=a.indices 17+1)
    (left : ∀ i<n,readComplex a.memory (a.indices 15) i=star (u i))
    (right : ∀ i<n,readComplex a.memory (a.indices 16) i=v i) :
    ∃ f,execute materializedMomentDot (18*n+20) a=some f ∧ Halted materializedMomentDot f ∧
      readComplex f.memory (a.indices 17) 0=(8:ℂ)*(∑ i∈Finset.range n,star (u i)*v i) ∧
      (∀ x,x<a.indices 17 ∨ a.indices 17+2≤x → f.memory x=a.memory x) ∧
      (∀ k,11≤k → f.indices k=a.indices k) := by
  obtain ⟨b,ex,hb,_,value,mem,ix,_⟩ := dotProgram_correct a pc
  let c := {b with pc:=0}
  obtain ⟨scale,hs⟩ := scale_moment_dot c rfl
  let f := relocateState dotProgram.length (afterScaleMomentDot c)
  have ptr : c.indices 17=a.indices 17 := ix _ (by decide)
  have next : c.indices 185325=a.indices 17+1 := (ix _ (by decide)).trans adjacent
  have val : readComplex c.memory (a.indices 17) 0=∑ i∈Finset.range n,star (u i)*v i := by
    rw [show readComplex c.memory (a.indices 17) 0=prefixValue a (a.indices 0) from value,count]
    unfold prefixValue
    apply Finset.sum_congr rfl
    intro i hi
    rw [left i (Finset.mem_range.mp hi),stride,one_mul,right i (Finset.mem_range.mp hi)]
  refine ⟨f,?_,halted_sequence _ _ _ hs,?_,?_,?_⟩
  · have seq := execute_sequence _ _ _ _ _ _ _ ex hb scale
    simpa only [materializedMomentDot,f,count,show 18*n+12+1+7=18*n+20 by omega] using seq
  · apply Complex.ext
    · simpa [f,relocateState,afterScaleMomentDot,readComplex,ptr,next,Complex.mul_re,Complex.mul_im,mul_comm] using
        congrArg (fun x : ℝ=>8*x) (congrArg Complex.re val)
    · simpa [f,relocateState,afterScaleMomentDot,readComplex,ptr,next,Complex.mul_re,Complex.mul_im,mul_comm] using
        congrArg (fun x : ℝ=>8*x) (congrArg Complex.im val)
  · intro x hx
    change (afterScaleMomentDot c).memory x=a.memory x
    simp only [afterScaleMomentDot,ptr,next,Function.update_of_ne (show x≠a.indices 17 by omega),
      Function.update_of_ne (show x≠a.indices 17+1 by omega)]
    exact mem x hx
  · intro k hk;exact ix k hk
#print axioms scale_moment_dot
#print axioms materialized_moment_dot
end NLARootBatch.MomentConstruction
end
