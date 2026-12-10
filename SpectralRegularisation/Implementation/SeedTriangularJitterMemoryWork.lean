module

public import SpectralRegularisation.Implementation.SeedDescendingVandermondeMemoryWork

@[expose] public section

/-! Pure memory specification for the executed in-place real diagonal loop.
The recursive update function is a proof specification, not an opcode. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularJitterMemory

def diagonalAddress (n base j : ℕ) : ℕ := base+2*(j*n+j)

def shiftedMemory (n base : ℕ) (step : ℝ) : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0,memory=>memory
  | done+1,memory=>Function.update (shiftedMemory n base step done memory)
      (diagonalAddress n base done) (memory (diagonalAddress n base done)+(done:ℝ)*step)

theorem diagonalAddress_linear (n base j : ℕ) :
    diagonalAddress n base j=base+(2*(n+1))*j := by
  unfold diagonalAddress
  ring

theorem diagonalAddress_strictMono (n base : ℕ) : StrictMono (diagonalAddress n base) := by
  intro i j hij
  have hm : (2*(n+1))*i < (2*(n+1))*j := Nat.mul_lt_mul_of_pos_left hij (by omega)
  simpa only [diagonalAddress_linear] using Nat.add_lt_add_left hm base

theorem diagonalAddress_injective (n base : ℕ) : Function.Injective (diagonalAddress n base) :=
  (diagonalAddress_strictMono n base).injective

theorem diagonalAddress_next (n base j : ℕ) :
    diagonalAddress n base (j+1)=diagonalAddress n base j+(2*n+2) := by
  unfold diagonalAddress
  ring

theorem diagonalAddress_bounds (n base j : ℕ) (hj : j < n) :
    base ≤ diagonalAddress n base j ∧ diagonalAddress n base j < base+2*(n*n) := by
  have hb:=NLASeedDescendingVandermondeMemory.flatten_lt n j j hj hj
  unfold diagonalAddress
  omega

theorem shiftedMemory_outside (n base : ℕ) (step : ℝ) (done : ℕ) (memory : ℕ → ℝ) (x : ℕ) :
    (∀ j,j < done → x≠diagonalAddress n base j) →
    shiftedMemory n base step done memory x=memory x := by
  induction done with
  | zero => intro h;rfl
  | succ done ih =>
    intro h
    rw [shiftedMemory,Function.update_of_ne (h done (by omega))]
    exact ih (fun j hj=>h j (by omega))

theorem shiftedMemory_unprocessed (n base : ℕ) (step : ℝ) (done j : ℕ) (memory : ℕ → ℝ)
    (hj : done ≤ j) :
    shiftedMemory n base step done memory (diagonalAddress n base j)=memory (diagonalAddress n base j) := by
  apply shiftedMemory_outside
  intro i hi he
  have heq:=diagonalAddress_injective n base he
  omega

theorem shiftedMemory_processed (n base : ℕ) (step : ℝ) (done j : ℕ) (memory : ℕ → ℝ)
    (hj : j < done) :
    shiftedMemory n base step done memory (diagonalAddress n base j)=
      memory (diagonalAddress n base j)+(j:ℝ)*step := by
  induction done generalizing j with
  | zero => omega
  | succ done ih =>
    by_cases he : j=done
    · subst j
      simp [shiftedMemory]
    · have hne : diagonalAddress n base j≠diagonalAddress n base done := by
        intro h
        exact he (diagonalAddress_injective n base h)
      rw [shiftedMemory,Function.update_of_ne hne]
      exact ih j (by omega)

theorem shiftedMemory_frame (n base : ℕ) (step : ℝ) (done : ℕ) (memory : ℕ → ℝ)
    (hdone : done ≤ n) (x : ℕ) (hx : x < base ∨ base+2*(n*n) ≤ x) :
    shiftedMemory n base step done memory x=memory x := by
  apply shiftedMemory_outside
  intro j hj
  have hb:=diagonalAddress_bounds n base j (by omega)
  rcases hx with hx|hx <;> omega

end NLASeedTriangularJitterMemory
end
