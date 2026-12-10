module

public import SpectralRegularisation.Implementation.RootBatchMomentPairSetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
/-- Reserve addresses arithmetically. No vacant table entry is initialized,
read or scanned. The sparse writes are performed by the subsequent loops. -/
def reserveMomentArena : List Assignment := [
  .literal 192108 0,.literal 192107 1,.literal 192106 2,
  .add 192100 31 192108,
  .mul 192104 192109 192407,.mul 192104 192104 192408,
  .add 192101 192104 192407,.add 192101 192101 192107,
  .mul 192105 192101 192101,.mul 192105 192105 192106,
  .add 31 192100 192105]
theorem reserve_moment_arena (a : MachineState) (pc : a.pc=0) :
    let f:=run reserveMomentArena a
    execute (program reserveMomentArena) 11 a=some f ∧ Halted (program reserveMomentArena) f ∧
      f.indices 192100=a.indices 31 ∧
      f.indices 192104=(a.indices 192109*a.indices 192407)*a.indices 192408 ∧
      f.indices 192101=(a.indices 192109*a.indices 192407)*a.indices 192408+a.indices 192407+1 ∧
      f.indices 31=a.indices 31+2*((a.indices 192109*a.indices 192407)*a.indices 192408+a.indices 192407+1)^2 ∧
      f.memory=a.memory ∧ f.registers=a.registers := by
  intro f
  obtain ⟨ex,hf,_⟩:=program_correct reserveMomentArena a pc
  refine ⟨ex,hf,?_,?_,?_,?_,run_memory _ _,run_reals _ _⟩ <;>
    simp [f,reserveMomentArena,run,applyAssignment,destination,value,pow_two,Nat.mul_comm,Nat.mul_assoc]
theorem reserve_moment_arena_index (a : MachineState) (k : ℕ)
    (outside : k∉[31,192100,192101,192104,192105,192106,192107,192108]) :
    (run reserveMomentArena a).indices k=a.indices k := by
  apply run_index_outside
  intro ins member equal
  have all : reserveMomentArena.all (fun ins=>decide (destination ins∈
      [31,192100,192101,192104,192105,192106,192107,192108]))=true := by decide +kernel
  have hit:=of_decide_eq_true ((List.all_eq_true.mp all) ins member)
  exact outside (equal ▸ hit)
theorem moment_feature_id_fit (levels k q h j c : ℕ) (lh : h<levels) (jk : j<k) (cq : c<q) :
    (h*k+j)*q+c<(levels*k)*q := by
  have bound:=Nat.mul_le_mul_right k (show h+1≤levels by omega)
  have row : h*k+j+1≤levels*k := by nlinarith
  have last:=Nat.mul_le_mul_right q row
  nlinarith
theorem moment_arena_positive_and_singleton_fit (levels k q i : ℕ) (ik : i<k) :
    0<(levels*k)*q+k+1 ∧ (levels*k)*q+i<(levels*k)*q+k+1 := by omega
#print axioms reserve_moment_arena
#print axioms reserve_moment_arena_index
#print axioms moment_feature_id_fit
#print axioms moment_arena_positive_and_singleton_fit
end NLARootBatch.MomentConstruction
end
