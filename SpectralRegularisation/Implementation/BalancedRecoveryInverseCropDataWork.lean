module

public import SpectralRegularisation.Implementation.BalancedRecoveryInverseCropProgramWork

@[expose] public section

/-! Charged setup/crop/return metadata for an actual compact inverse row.
The persistent natural words are ordinary inputs or earlier executed outputs.
No desired coefficient table, quotient or remainder witness is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryInverseCropData
open Polynomial DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABalancedRecoveryInverseCropProgram

theorem division_values (m N source inverse A : ℕ) (s : MachineState)
    (hM : s.indices 32000=m) (hN : s.indices 32005=N)
    (hSource : s.indices 32002=source) (hInverse : s.indices 32004=inverse)
    (hArena : s.indices 32006=A) :
    let t:=run divisionAssignments {s with pc:=0}
    t.indices 1041=N ∧ t.indices 1045=m+1 ∧ t.indices 1040=inverse ∧
      t.indices 1044=source ∧ t.indices 1047=A ∧ t.indices 32013=0 ∧
      t.indices 32014=1 ∧ t.indices 32015=2 ∧ t.memory=s.memory ∧
      t.registers=s.registers ∧
      (∀ i,i∉[1041,1045,1040,1044,1047,32013,32014,32015] → t.indices i=s.indices i) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals first
  | (solve | simp [divisionAssignments,run,applyAssignment,destination,value,hM,hN,hSource,hInverse,hArena])
  | (intro i hi;apply run_index_outside;intro a ha
     simp [divisionAssignments] at ha
     rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [destination])

theorem crop_values (radix m P wb A : ℕ) (s : MachineState)
    (hM : s.indices 32000=m) (hP : s.indices 1024=P) (hWB : s.indices 1026=wb)
    (hArena : s.indices 32006=A) (hZero : s.indices 32013=0)
    (hOne : s.indices 32014=1) (hTwo : s.indices 32015=2) :
    let t:=run (cropAssignments radix) {s with pc:=0}
    t.indices 0=m ∧ t.indices 1=m ∧ t.indices 16=A+2*(m+1) ∧
      t.indices 17=wb+(10+67*radix)*P ∧ t.indices 32007=wb+(10+67*radix)*P ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i,i∉[32016,32017,32007,16,0,1,17] → t.indices i=s.indices i) := by
  refine ⟨?_,?_,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals first
  | (solve | simp [cropAssignments,run,applyAssignment,destination,value,hM,hP,hWB,hArena,hZero,hOne,hTwo,Nat.mul_comm])
  | (intro i hi;apply run_index_outside;intro a ha
     simp [cropAssignments] at ha
     rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [destination])

theorem finish_values (m output : ℕ) (s : MachineState)
    (hM : s.indices 32000=m) (hOutput : s.indices 32007=output)
    (hZero : s.indices 32013=0) (hTwo : s.indices 32015=2) :
    let t:=run finishAssignments {s with pc:=0}
    t.indices 16=output ∧ t.indices 17=output+2*m ∧ t.indices 32008=output+2*m ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i,i∉[32017,32008,16,17] → t.indices i=s.indices i) := by
  refine ⟨?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals first
  | (solve | simp [finishAssignments,run,applyAssignment,destination,value,hM,hOutput,hZero,hTwo,Nat.mul_comm])
  | (intro i hi;apply run_index_outside;intro a ha
     simp [finishAssignments] at ha
     rcases ha with rfl|rfl|rfl|rfl <;> simp_all [destination])

theorem compact_base_after_remainder (radix m N A : ℕ) (hMN : m≤N) :
    A+2*(m+1)+2*m≤compactBase radix m N A := by
  unfold compactBase quotientWork
  omega

theorem division_front_eq_compact_base (radix m N A : ℕ) :
    quotientWork m N A+10*capacity m N+NLAToomRootExecution.scratchWords radix (capacity m N)=
      compactBase radix m N A := by
  rw [NLAToomPolynomialRowMachine.scratchWords_formula]
  unfold compactBase
  ring

theorem truncate_remainder (m : ℕ) (p S : ℂ[X]) (hS : S.Monic) (hDegree : S.natDegree=m) :
    NLANewtonReciprocal.truncate m (p %ₘ S)=p %ₘ S := by
  apply NLANewtonReciprocal.truncate_eq_self
  simpa only [degree_eq_natDegree hS.ne_zero,hDegree] using degree_modByMonic_lt p hS

end NLABalancedRecoveryInverseCropData
end
