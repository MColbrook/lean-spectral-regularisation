module

public import SpectralRegularisation.Implementation.StructuredInverseDFSReturnTraceWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSChildCopyStepsWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseDFSResultCopy
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSPreparationModel
  NLAStructuredInverseDFSGatherCall

def targetIndex (second : Bool) : ℕ := if second then 6045 else 6030

def target (N n w base : ℕ) (second : Bool) : ℕ :=
  if second then secondInverse N n w base else principal N n w base

def arguments (second : Bool) : List Assignment := [
  .add 1400 6002 6010,.add 1401 6002 6010,.add 1402 6002 6010,
  .add 1403 6046 6010,.add 1404 (targetIndex second) 6010]

def sources (second : Bool) : List Program := [program (arguments second),NLARectangularCropRows.cropProgram]

def copyClock (n : ℕ) : ℕ := n*(12*n+13)+16

theorem target_gap (N n w base : ℕ) (hSize : N=n+n) (second : Bool) :
    target N n w base second+2*n*n ≤ NLAStructuredInverseDFSLayout.childBase N n w base := by
  cases second
  · exact NLAStructuredInverseDFSChildCopySteps.source_before_child N n w base hSize false 0
  · rfl

theorem copy_result_trace (N n w base : ℕ) (hSize : N=n+n) (second : Bool) (s : MachineState)
    (hCore : CoreInputs N n w base s) (hCache : CacheValues N n w base s) :
    ∃ ticks final, ChainExecution (sources second) s ticks final ∧ ticks ≤ copyClock n ∧
      readRect final.memory (target N n w base second) n n =
        readRect s.memory (NLAStructuredInverseDFSLayout.childBase N n w base) n n ∧
      CoreInputs N n w base final ∧ CacheValues N n w base final ∧
      (∀ x, x < target N n w base second ∨ target N n w base second+2*n*n ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 6000 ≤ i → i ≤ 6052 → final.indices i=s.indices i) ∧
      (∀ i, 6100 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  have hChild := hCache (6046,NLAStructuredInverseDFSLayout.childBase N n w base) (by simp [cachePairs])
  have hTarget : s.indices (targetIndex second)=target N n w base second := by
    cases second
    · exact hCache (6030,principal N n w base) (by simp [cachePairs])
    · exact hCache (6045,secondInverse N n w base) (by simp [cachePairs])
  have hArgs :
      (run (arguments second) {s with pc:=0}).indices 1400=n ∧
      (run (arguments second) {s with pc:=0}).indices 1401=n ∧
      (run (arguments second) {s with pc:=0}).indices 1402=n ∧
      (run (arguments second) {s with pc:=0}).indices 1403=NLAStructuredInverseDFSLayout.childBase N n w base ∧
      (run (arguments second) {s with pc:=0}).indices 1404=target N n w base second := by
    cases second <;> simp_all [arguments,targetIndex,run,applyAssignment,value,destination,hCore.half,hCore.zero]
  have hBound : ∀ a ∈ arguments second, destination a < 6100 := by simp [arguments,destination]
  have hProtected : ∀ a ∈ arguments second, destination a < 6000 ∨ 6053 ≤ destination a := by simp [arguments,destination]
  obtain ⟨ticks,final,he,ht,hValue,hm,hiCore,hi,hr⟩ :=
    gather_call (arguments second) n n n (NLAStructuredInverseDFSLayout.childBase N n w base)
      (target N n w base second) s hArgs hBound hProtected le_rfl (Or.inr (target_gap N n w base hSize second))
  refine ⟨ticks,final,he,?_,hValue,?_,?_,hm,hiCore,hi,hr⟩
  · simpa only [copyClock,show (arguments second).length=5 from rfl] using ht
  · exact CoreInputs.transfer N n w base hCore (by intro i hlo hhi;exact hiCore i hlo (by omega))
  · exact NLAStructuredInverseDFSGatherProgram.CacheValues.transfer N n w base hCache hiCore

end NLAStructuredInverseDFSResultCopy
