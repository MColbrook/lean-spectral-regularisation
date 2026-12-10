module

public import SpectralRegularisation.Implementation.RootSeedClippingExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedClippingMachine
open DeterministicSpectralRegularisation NLARootSeedHessenbergPair

theorem clipWrite_outside (memory : ℕ → ℝ) (address : ℕ) (eta : ℝ) (b : ℕ)
    (h0 : b ≠ address) (h1 : b ≠ address+1) : clipWrite memory address eta b=memory b := by
  unfold clipWrite
  split  <;> simp [Function.update_apply,h0,h1]

theorem clipFold_outside (memory : ℕ → ℝ) (base n : ℕ) (eta : ℝ) (k b : ℕ) :
    (∀j, j < k → b ≠ base+2*n+j*(2*n+2) ∧ b ≠ base+2*n+j*(2*n+2)+1) →
      clipFold memory base n eta k b=memory b := by
  induction k with
  | zero => intro h;rfl
  | succ k ih =>
    intro h
    rw [clipFold]
    exact (clipWrite_outside _ _ _ b (h k (by omega)).1 (h k (by omega)).2).trans
      (ih (fun j hj => h j (by omega)))

theorem Output.span_frame {initial f : MachineState} (h : Output initial f) :
    SpanFrame initial f (initial.indices 15) (initial.indices 0) := by
  intro b hOutside
  rw [h.memory]
  apply clipFold_outside
  intro j hj
  have hr : j+1 < initial.indices 0:=by omega
  have hc : j < initial.indices 0:=by omega
  have hb0:=matrix_word_bound (initial.indices 0) (j+1) j 0 hr hc (by decide)
  have hb1:=matrix_word_bound (initial.indices 0) (j+1) j 1 hr hc (by decide)
  have heq : initial.indices 15+2*initial.indices 0+j*(2*initial.indices 0+2)=
      initial.indices 15+2*(initial.indices 0*(j+1)+j) := by ring
  rw [heq]
  constructor
  · intro he
    rcases hOutside with hlow|hhigh  <;> omega
  · intro he
    rcases hOutside with hlow|hhigh  <;> omega

end NLARootSeedClippingMachine
end
