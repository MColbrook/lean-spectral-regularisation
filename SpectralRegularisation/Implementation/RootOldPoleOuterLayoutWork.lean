module

public import SpectralRegularisation.Implementation.RootOldPoleOuterProductWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Actual natural-index allocation and ABI for the width-one outer product.
Its complete matrix-kernel workspace has an explicit quadratic frontier;
the fixed scheme parameters affect only a constant literal in the program. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleOuterLayout
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLAUniformThinProductSetup NLAUniformThinProductGridInvariant

def paddingCost (q R : ℕ) : ℕ := 22+3*(R*q*q)

def endPointer (q R n frontier : ℕ) : ℕ := frontier+4*(n*n)+2*n+paddingCost q R

def setupAssignments (q R : ℕ) : List Assignment := [
  .literal 106290 0,.add 106210 0 106290,.add 106200 31 106290,
  .mul 106212 106210 106210,.add 106213 106212 106212,
  .add 106214 106213 106213,.add 106215 106210 106210,
  .literal 106216 (paddingCost q R),
  .add 106201 106200 106214,.add 106201 106201 106215,
  .add 106201 106201 106216,
  .add 1600 106210 106290,.literal 1601 1,
  .add 1602 91094 106290,.add 1603 91095 106290,.add 1604 106200 106290]

def finishAssignments : List Assignment :=
  [.add 0 106210 106290,.add 31 106201 106290]

theorem assignment_lengths (q R : ℕ) :
    (setupAssignments q R).length=16 ∧ finishAssignments.length=2 := ⟨rfl,rfl⟩

theorem fresh_base_width_one (n left right output : ℕ)
    (hL : left+2*n ≤ output) (hR : right+2*n ≤ output) :
    freshBase n 1 left right output=output+2*n*n := by
  unfold freshBase
  simp only [Nat.mul_one]
  apply max_eq_right
  exact max_le (hL.trans (Nat.le_add_right _ _)) (hR.trans (Nat.le_add_right _ _))

theorem workspace_width_one (q R n left right output : ℕ)
    (hL : left+2*n ≤ output) (hR : right+2*n ≤ output) :
    workspaceEnd q R n 1 left right output=endPointer q R n output := by
  have hFresh:=fresh_base_width_one n left right output hL hR
  have hP : paddedOrder n 1=n := by
    simp [paddedOrder,NLAThinProductBlocking.blockCount]
  have hRaw : NLAMatrixRootSetup.rawEnd 1 (tileA n 1 left right output)
      (tileB n 1 left right output) (tileC n 1 left right output)=
      tileC n 1 left right output+2 := by
    simp only [NLAMatrixRootSetup.rawEnd,tileC,tileB,Nat.mul_one]
    omega
  have hLog : Nat.clog q 1=0 := Nat.clog_of_right_le_one (by decide) q
  unfold workspaceEnd NLAUniformMatrixRoot.workspaceEnd
  simp only [hLog,pow_zero,Nat.mul_one,Nat.mul_zero,Nat.add_zero]
  rw [hRaw]
  simp only [tileC,tileB,tileA,hP,hFresh,Nat.mul_one,Nat.mul_assoc]
  unfold endPointer paddingCost
  simp only [Nat.mul_assoc]
  omega

theorem end_covers_output (q R n frontier : ℕ) :
    frontier+2*(n*n) ≤ endPointer q R n frontier := by
  unfold endPointer paddingCost
  omega

theorem setup_values (q R : ℕ) (s : MachineState) :
    (run (setupAssignments q R) s).indices 106210=s.indices 0 ∧
      (run (setupAssignments q R) s).indices 106200=s.indices 31 ∧
      (run (setupAssignments q R) s).indices 106201=endPointer q R (s.indices 0) (s.indices 31) ∧
      (run (setupAssignments q R) s).indices 106290=0 ∧
      RawInputs (s.indices 0) 1 (s.indices 91094) (s.indices 91095) (s.indices 31)
        (run (setupAssignments q R) s) := by
  have hValues : (run (setupAssignments q R) s).indices 106210=s.indices 0 ∧
      (run (setupAssignments q R) s).indices 106200=s.indices 31 ∧
      (run (setupAssignments q R) s).indices 106201=endPointer q R (s.indices 0) (s.indices 31) ∧
      (run (setupAssignments q R) s).indices 106290=0 := by
    simp [setupAssignments,run,applyAssignment,destination,value,endPointer]
    omega
  refine ⟨hValues.1,hValues.2.1,hValues.2.2.1,hValues.2.2.2,?_⟩
  constructor <;> simp [setupAssignments,run,applyAssignment,destination,value]

theorem setup_frame (q R : ℕ) (s : MachineState) :
    (run (setupAssignments q R) s).memory=s.memory ∧
      (run (setupAssignments q R) s).registers=s.registers ∧
      ∀ i,(i < 1600 ∨ 1605 ≤ i) → (i < 106200 ∨ 106300 ≤ i) →
        (run (setupAssignments q R) s).indices i=s.indices i := by
  refine ⟨run_memory _ _,run_reals _ _,?_⟩
  intro i hi hPrivate
  apply run_index_outside
  intro a ha
  simp only [setupAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [destination] <;> omega

theorem finish_values (s : MachineState) (hz : s.indices 106290=0) :
    (run finishAssignments s).indices 0=s.indices 106210 ∧
      (run finishAssignments s).indices 31=s.indices 106201 := by
  simp [finishAssignments,run,applyAssignment,destination,value,hz]

theorem finish_frame (s : MachineState) :
    (run finishAssignments s).memory=s.memory ∧ (run finishAssignments s).registers=s.registers ∧
      ∀ i,i≠0 → i≠31 → (run finishAssignments s).indices i=s.indices i := by
  refine ⟨run_memory _ _,run_reals _ _,?_⟩
  intro i h0 h31
  apply run_index_outside
  intro a ha
  simp only [finishAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl <;> simp only [destination] <;> assumption

end NLARootOldPoleOuterLayout
end
