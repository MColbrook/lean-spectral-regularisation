module

public import SpectralRegularisation.Implementation.StructuredSchurUpdateSetupWork

@[expose] public section

noncomputable section
namespace NLAStructuredSchurUpdateGeometry
open NLAStructuredSchurUpdateProgram

def leftEnd (q R : ℕ) (d : Data) : ℕ :=
  NLADenseSkinnyGridInvariant.workspaceEnd q R d.n d.w d.k d.u1 (freshBase d)
def lowerLeftEnd (q R : ℕ) (d : Data) : ℕ :=
  NLADenseSkinnyGridInvariant.workspaceEnd q R d.n d.w d.c (freshBase d) (tempCL d)
def rightEnd (q R : ℕ) (d : Data) : ℕ :=
  NLASkinnyDenseProgram.workspaceEnd q R d.n d.w d.k d.v1 (tempR d)
def upperRightEnd (q R : ℕ) (d : Data) : ℕ :=
  NLASkinnyDenseProgram.workspaceEnd q R d.n d.w d.b (tempR d) (tempRB d)
def workspaceEnd (q R : ℕ) (d : Data) : ℕ :=
  max (temporaryEnd d) (max (leftEnd q R d) (max (lowerLeftEnd q R d) (max (rightEnd q R d) (upperRightEnd q R d))))

theorem local_ends (q R : ℕ) (d : Data) :
    temporaryEnd d ≤ workspaceEnd q R d ∧ leftEnd q R d ≤ workspaceEnd q R d ∧
      lowerLeftEnd q R d ≤ workspaceEnd q R d ∧ rightEnd q R d ≤ workspaceEnd q R d ∧
      upperRightEnd q R d ≤ workspaceEnd q R d := by
  unfold workspaceEnd
  exact ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _),
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)⟩

theorem temp_bounds (d : Data) :
    freshBase d ≤ tempCL d ∧ tempCL d ≤ tempR d ∧ tempR d ≤ tempRB d ∧
      tempRB d ≤ tempU d ∧ tempU d ≤ tempV d ∧ tempV d+words d = temporaryEnd d := by
  exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _,Nat.le_add_right _ _,
    Nat.le_add_right _ _,Nat.le_add_right _ _,rfl⟩

theorem window_outside (lo hi base stop x : ℕ) (hlo : base ≤ lo) (hhi : hi ≤ stop)
    (hx : x < base ∨ stop ≤ x) : x < lo ∨ hi ≤ x := by omega

theorem left_windows (q R : ℕ) (d : Data) (x : ℕ)
    (hx : x < freshBase d ∨ workspaceEnd q R d ≤ x) :
    (x < freshBase d ∨ freshBase d+2*d.n*d.w ≤ x) ∧
    (x < NLADenseSkinnySetup.freshBase d.n d.w d.k d.u1 (freshBase d) ∨ leftEnd q R d ≤ x) := by
  have hTemp : freshBase d+words d ≤ temporaryEnd d := by
    unfold temporaryEnd tempV tempU tempRB tempR tempCL
    omega
  constructor
  · apply window_outside _ _ _ _ x (le_refl _) _ hx
    simpa only [words] using hTemp.trans (local_ends q R d).1
  · apply window_outside _ _ _ _ x _ (local_ends q R d).2.1 hx
    have h := (NLADenseSkinnyGeometry.fresh_covers d.n d.w d.k d.u1 (freshBase d)).2.2
    omega

theorem lower_left_windows (q R : ℕ) (d : Data) (x : ℕ)
    (hx : x < freshBase d ∨ workspaceEnd q R d ≤ x) :
    (x < tempCL d ∨ tempCL d+2*d.n*d.w ≤ x) ∧
    (x < NLADenseSkinnySetup.freshBase d.n d.w d.c (freshBase d) (tempCL d) ∨ lowerLeftEnd q R d ≤ x) := by
  have hTemp : tempCL d+words d ≤ temporaryEnd d := by
    unfold temporaryEnd tempV tempU tempRB tempR
    omega
  have hBase : freshBase d ≤ tempCL d := (temp_bounds d).1
  constructor
  · apply window_outside _ _ _ _ x hBase _ hx
    simpa only [words] using hTemp.trans (local_ends q R d).1
  · apply window_outside _ _ _ _ x _ (local_ends q R d).2.2.1 hx
    have h := (NLADenseSkinnyGeometry.fresh_covers d.n d.w d.c (freshBase d) (tempCL d)).2.2
    omega

theorem right_windows (q R : ℕ) (d : Data) (x : ℕ)
    (hx : x < freshBase d ∨ workspaceEnd q R d ≤ x) :
    (x < tempR d ∨ tempR d+2*d.w*d.n ≤ x) ∧
    (x < NLASkinnyDenseProgram.freshBase d.n d.w d.k d.v1 (tempR d) ∨ rightEnd q R d ≤ x) := by
  have hTemp : tempR d+words d ≤ temporaryEnd d := by
    unfold temporaryEnd tempV tempU tempRB
    omega
  have hBase : freshBase d ≤ tempR d := (temp_bounds d).1.trans (temp_bounds d).2.1
  constructor
  · apply window_outside _ _ _ _ x hBase _ hx
    have h := hTemp.trans (local_ends q R d).1
    simpa only [words,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h
  · apply window_outside _ _ _ _ x _ (local_ends q R d).2.2.2.1 hx
    have h := (NLASkinnyDenseSetup.fresh_covers d.n d.w d.k d.v1 (tempR d)).2.2
    omega

theorem upper_right_windows (q R : ℕ) (d : Data) (x : ℕ)
    (hx : x < freshBase d ∨ workspaceEnd q R d ≤ x) :
    (x < tempRB d ∨ tempRB d+2*d.w*d.n ≤ x) ∧
    (x < NLASkinnyDenseProgram.freshBase d.n d.w d.b (tempR d) (tempRB d) ∨ upperRightEnd q R d ≤ x) := by
  have hTemp : tempRB d+words d ≤ temporaryEnd d := by
    unfold temporaryEnd tempV tempU
    omega
  have hBase : freshBase d ≤ tempRB d :=
    ((temp_bounds d).1.trans (temp_bounds d).2.1).trans (temp_bounds d).2.2.1
  constructor
  · apply window_outside _ _ _ _ x hBase _ hx
    have h := hTemp.trans (local_ends q R d).1
    simpa only [words,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h
  · apply window_outside _ _ _ _ x _ (local_ends q R d).2.2.2.2 hx
    have h := (NLASkinnyDenseSetup.fresh_covers d.n d.w d.b (tempR d) (tempRB d)).2.2
    omega

end NLAStructuredSchurUpdateGeometry
