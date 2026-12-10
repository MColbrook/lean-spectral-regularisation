module

public import SpectralRegularisation.Implementation.RootBatchMomentIntegerCellWork
public import SpectralRegularisation.Implementation.OrdinaryComplexDotExecutionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
def momentStoreArguments : List Assignment := [
  .literal 185216 2,.literal 185217 1,.literal 185218 0,
  .mul 185210 191102 191101,.add 185210 185210 191103,.mul 185210 185210 185216,
  .add 185214 191100 185210,.add 185215 185214 185217,
  .add 185211 185393 185218,.add 185212 185211 185217]
def momentStoreAddress (a : MachineState) := a.indices 191100+2*(a.indices 191102*a.indices 191101+a.indices 191103)
def storeMoment := sequenceProgram (program momentStoreArguments) integerCellCopy
/-- Write only the requested sparse moment slot. The W-by-W address arena
is never initialized or traversed by this program. -/
theorem store_moment (a : MachineState) (pc : a.pc=0) :
    ∃ f,execute storeMoment 15 a=some f ∧ Halted storeMoment f ∧
      NLAPolynomialDegree.readComplex f.memory (momentStoreAddress a) 0=
        NLAPolynomialDegree.readComplex a.memory (a.indices 185393) 0 ∧
      (∀ x,x≠momentStoreAddress a → x≠momentStoreAddress a+1 → f.memory x=a.memory x) ∧
      (∀ k,k<185210 ∨ 185219≤k → f.indices k=a.indices k) ∧
      (∀ k,k<185220 ∨ 185222≤k → f.registers k=a.registers k) := by
  obtain ⟨setup,hs,_⟩ := program_correct momentStoreArguments a pc
  let b := {run momentStoreArguments a with pc:=0}
  have cfg : b.indices 185211=a.indices 185393 ∧ b.indices 185212=a.indices 185393+1 ∧
      b.indices 185214=momentStoreAddress a ∧ b.indices 185215=momentStoreAddress a+1 := by
    simp [b,momentStoreArguments,momentStoreAddress,run,applyAssignment,destination,value,Nat.mul_comm]
  rcases cfg with ⟨src,si,dst,di⟩
  have bm : b.memory=a.memory := run_memory _ _
  obtain ⟨copy,hc⟩ := integer_cell_copy b rfl
  let f := relocateState (program momentStoreArguments).length (afterIntegerCellCopy b)
  refine ⟨f,execute_sequence _ _ _ _ _ _ _ setup hs copy,halted_sequence _ _ _ hc,?_,?_,?_,?_⟩
  · apply Complex.ext <;> simp [f,relocateState,afterIntegerCellCopy,NLAPolynomialDegree.readComplex,src,si,dst,di,bm]
  · intro x h0 h1
    simp [f,relocateState,afterIntegerCellCopy,dst,di,bm,Function.update_of_ne h0,Function.update_of_ne h1]
  · intro k hk
    change (run momentStoreArguments a).indices k=a.indices k
    apply run_index_outside
    intro ins member equal
    have all : momentStoreArguments.all (fun q=>decide (185210≤destination q ∧ destination q<185219))=true := by decide +kernel
    have bounds := of_decide_eq_true ((List.all_eq_true.mp all) ins member)
    omega
  · intro k hk
    change (afterIntegerCellCopy b).registers k=a.registers k
    simp only [afterIntegerCellCopy,Function.update_of_ne (show k≠185220 by omega),Function.update_of_ne (show k≠185221 by omega)]
    exact congrFun (run_reals momentStoreArguments a) k
theorem moment_slot_live (a : MachineState)
    (alpha : a.indices 191102<a.indices 191101) (beta : a.indices 191103<a.indices 191101)
    (arena : a.indices 191100+2*(a.indices 191101*a.indices 191101)≤a.indices 31) :
    momentStoreAddress a+2≤a.indices 31 := by
  have bound := Nat.mul_le_mul_right (a.indices 191101) alpha
  rw [Nat.succ_mul] at bound
  unfold momentStoreAddress
  omega
#print axioms store_moment
#print axioms moment_slot_live
end NLARootBatch.MomentConstruction
end
