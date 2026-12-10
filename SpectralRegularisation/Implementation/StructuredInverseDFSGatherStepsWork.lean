module

public import SpectralRegularisation.Implementation.StructuredInverseDFSPreparationModelWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSGatherSteps
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSGatherProgram
  NLAStructuredInverseDFSGatherCall NLAStructuredInverseDFSGatherTraces NLAStructuredInverseDFSPreparationModel
local notation "Step" => ((Fin 2 × Fin 2) ⊕ Fin 2)

def stepRows (n w : ℕ) : Step → ℕ
  | .inl _ => n
  | .inr _ => w
def stepSource (N n w base : ℕ) : Step → ℕ
  | .inl (row,column) => base+2*(row.val*n*N+column.val*n)
  | .inr column => inputV N w base+2*column.val*n
def stepDestination (N n w base : ℕ) : Step → ℕ
  | .inl (row,column) => blockDestination N n w base row column
  | .inr column => if column.val=0 then leftV N n w base else rightV N n w base
def stepClock (n w : ℕ) : Step → ℕ
  | .inl _ => n*(12*n+13)+23
  | .inr _ => w*(12*n+13)+18
def stepSources : Step → List Program
  | .inl (row,column) => squareSources row column
  | .inr column => vectorSources column
def steps : List Step := [.inl (0,0),.inl (0,1),.inl (1,0),.inl (1,1),.inr 0,.inr 1]

theorem step_source_span (N n w base : ℕ) (hN : N = n+n) (step : Step) :
    stepSource N n w base step+2*stepRows n w step*N ≤ inputEnd N w base := by
  cases step with
  | inl pair => exact square_input_span N n w base hN pair.1 pair.2
  | inr column => exact vector_input_span N n w base hN column

theorem step_destination_bounds (N n w base : ℕ) (step : Step) :
    inputEnd N w base ≤ stepDestination N n w base step ∧
      stepDestination N n w base step+2*stepRows n w step*n ≤ firstBase N n w base := by
  cases step with
  | inl pair =>
    rcases pair with ⟨row,column⟩
    fin_cases row <;> fin_cases column <;>
      dsimp [stepDestination,stepRows,blockDestination,firstBase,rightV,leftV,lowerRight,lower,upper,principal]
    all_goals constructor <;> nlinarith
  | inr column =>
    fin_cases column <;> dsimp [stepDestination,stepRows,firstBase,rightV,leftV,lowerRight,lower,upper,principal]
    all_goals constructor <;> nlinarith

theorem steps_ordered (N n w base : ℕ) :
    steps.Pairwise (fun a b => stepDestination N n w base a+2*stepRows n w a*n ≤ stepDestination N n w base b) := by
  simp [steps,List.pairwise_cons,stepDestination,stepRows,blockDestination,firstBase,rightV,leftV,
    lowerRight,lower,upper,principal,Nat.add_assoc,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem steps_sources : steps.flatMap stepSources = NLAStructuredInverseDFSGatherProgram.sources := by rfl

theorem step_trace (N n w base : ℕ) (hSize : N = n+n) (step : Step) (s : MachineState)
    (hCore : CoreInputs N n w base s) (hCache : CacheValues N n w base s) :
    ∃ ticks final, ChainExecution (stepSources step) s ticks final ∧ ticks ≤ stepClock n w step ∧
      readRect final.memory (stepDestination N n w base step) (stepRows n w step) n =
        stridedRect s.memory (stepSource N n w base step) (stepRows n w step) N n ∧
      CoreInputs N n w base final ∧ CacheValues N n w base final ∧
      (∀ x, x < stepDestination N n w base step ∨
        stepDestination N n w base step+2*stepRows n w step*n ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 6000 ≤ i → i ≤ 6052 → final.indices i = s.indices i) ∧
      (∀ i, 6100 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  cases step with
  | inl pair =>
    rcases pair with ⟨row,column⟩
    obtain ⟨ticks,final,he,ht,hValue,hCacheF,hm,hiCore,hi,hr⟩ := square_trace N n w base hSize row column s
      hCore.dimension hCore.half hCore.base_eq hCore.zero hCore.two hCache
    exact ⟨ticks,final,he,ht,hValue.trans (stridedRect_square_block N n base row.val column.val s.memory).symm,
      CoreInputs.transfer N n w base hCore (by intro i hlo hhi;exact hiCore i hlo (by omega)),hCacheF,hm,hiCore,hi,hr⟩
  | inr column =>
    obtain ⟨ticks,final,he,ht,hValue,hCacheF,hm,hiCore,hi,hr⟩ := vector_trace N n w base hSize column s
      hCore.dimension hCore.half hCore.width hCore.zero hCache
    exact ⟨ticks,final,he,ht,hValue,
      CoreInputs.transfer N n w base hCore (by intro i hlo hhi;exact hiCore i hlo (by omega)),hCacheF,hm,hiCore,hi,hr⟩

end NLAStructuredInverseDFSGatherSteps
