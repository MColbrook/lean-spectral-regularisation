module

public import SpectralRegularisation.Implementation.StructuredInverseDFSChildCopyProgramWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSChildCopySteps
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSPreparationModel
  NLAStructuredInverseDFSGatherCall NLAStructuredInverseDFSChildCopyProgram

theorem source_before_child (N n w base : ℕ) (hSize : N=n+n) (second : Bool) (step : Fin 4) :
    source N n w base second step+2*rows n w step*cols n w step ≤ NLAStructuredInverseDFSLayout.childBase N n w base := by
  subst N
  cases second <;> fin_cases step
  all_goals simp [source,rows,cols,NLAStructuredInverseDFSLayout.childBase,secondInverse,firstData,firstBase,rightV,leftV,lowerRight,lower,upper,
    principal,inputEnd,inputNodes,inputV,inputU,NLAStructuredInverseSchurProgram.liveEnd,
    NLAStructuredInverseSchurProgram.schurBase,NLAStructuredInverseSchurProgram.correction,
    NLAStructuredInverseSchurProgram.lowerSolve,NLAStructuredInverseSchurProgram.upperSolve,
    NLAStructuredInverseSchurProgram.schurV,NLAStructuredInverseSchurProgram.schurU,
    NLAStructuredInverseSchurProgram.rightFactor,NLAStructuredInverseSchurProgram.leftFactor,
    NLAStructuredInverseSchurProgram.thinWords,NLAStructuredInverseSchurProgram.squareWords]
  all_goals nlinarith

theorem target_bounds (N n w base : ℕ) (step : Fin 4) :
    NLAStructuredInverseDFSLayout.childBase N n w base ≤ target N n w base step ∧
      target N n w base step+2*rows n w step*cols n w step ≤ inputEnd n w (NLAStructuredInverseDFSLayout.childBase N n w base) := by
  fin_cases step <;> simp [target,rows,cols,inputEnd,inputNodes,inputV,inputU]
  all_goals repeat' apply And.intro
  all_goals nlinarith

theorem targets_ordered (N n w base : ℕ) :
    steps.Pairwise (fun a b => target N n w base a+2*rows n w a*cols n w a ≤ target N n w base b) := by
  simp [steps,List.pairwise_cons,target,rows,cols,inputU,inputV,inputNodes,
    Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.add_assoc]

theorem copyClock_eq (n w : ℕ) : (steps.map (stepClock n w)).sum=copyClock n w := by
  simp [steps,stepClock,rows,cols,copyClock] <;> ring

theorem copy_step_trace (N n w base : ℕ) (hSize : N=n+n) (second : Bool) (step : Fin 4) (s : MachineState)
    (hCore : CoreInputs N n w base s) (hCache : CacheValues N n w base s) :
    ∃ ticks final, ChainExecution (stepSources second step) s ticks final ∧ ticks ≤ stepClock n w step ∧
      readRect final.memory (target N n w base step) (rows n w step) (cols n w step) =
        readRect s.memory (source N n w base second step) (rows n w step) (cols n w step) ∧
      CoreInputs N n w base final ∧ CacheValues N n w base final ∧
      (∀ x, x < target N n w base step ∨ target N n w base step+2*rows n w step*cols n w step ≤ x →
        final.memory x=s.memory x) ∧
      (∀ i, 6000 ≤ i → i ≤ 6052 → final.indices i=s.indices i) ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  have hDest : ∀ a ∈ arguments second step, destination a < 6100 := by
    cases second <;> fin_cases step <;> simp [arguments,columnArgument,destination]
  have hProtected : ∀ a ∈ arguments second step, destination a < 6000 ∨ 6053 ≤ destination a := by
    cases second <;> fin_cases step <;> simp [arguments,columnArgument,destination]
  have hSeparate : source N n w base second step+2*rows n w step*cols n w step ≤ target N n w base step :=
    (source_before_child N n w base hSize second step).trans (target_bounds N n w base step).1
  obtain ⟨ticks,final,he,ht,hValue,hm,hiCore,hi,hr⟩ :=
    gather_call (arguments second step) (rows n w step) (cols n w step) (cols n w step)
      (source N n w base second step) (target N n w base step) s
      (arguments_values N n w base second step s hCore hCache) hDest hProtected le_rfl (Or.inl hSeparate)
  have hLength : (arguments second step).length=5 := rfl
  refine ⟨ticks,final,he,?_,hValue,?_,?_,hm,hiCore,hi,hr⟩
  · simpa only [stepClock,hLength] using ht
  · exact CoreInputs.transfer N n w base hCore (by intro i hlo hhi;exact hiCore i hlo (by omega))
  · exact NLAStructuredInverseDFSGatherProgram.CacheValues.transfer N n w base hCache hiCore

end NLAStructuredInverseDFSChildCopySteps
