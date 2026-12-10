module

public import SpectralRegularisation.Implementation.RootBatchPenaltyMeshErrorWork

@[expose] public section

/-! The two real packed transforms of the explicit complex matrix,
followed by contraction with the other real sign vector, give the real
and negative imaginary components required by the Frobenius coefficient. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Proxy
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootBatch.Log

theorem complex_sum_im {α : Type*} (s : Finset α) (f : α→ℂ) : (∑ i∈s,f i).im=∑ i∈s,(f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [Finset.sum_insert ha,Complex.add_im,ih]

theorem packed_contraction {n : ℕ} (A : CMatrix n) (u v : Fin n→ℝ) (r b : Fin n→ℝ)
    (real : ∀ i,r i=∑ j,(A i j).re*v j) (imag : ∀ i,b i=∑ j,(A i j).im*v j) :
    Matrix.trace (Aᴴ*realDirection u v)=(⟨∑ i,r i*u i,-∑ i,b i*u i⟩:ℂ) := by
  rw [trace_cross]
  apply Complex.ext
  · rw [complex_sum_re]
    apply Finset.sum_congr rfl;intro i hi
    rw [real i,Finset.sum_mul,complex_sum_re]
    apply Finset.sum_congr rfl;intro j hj
    simp [realDirection,rowOuter,Complex.mul_re];ring
  · rw [complex_sum_im,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl;intro i hi
    rw [imag i,Finset.sum_mul,←Finset.sum_neg_distrib,complex_sum_im]
    apply Finset.sum_congr rfl;intro j hj
    simp [realDirection,rowOuter,Complex.mul_im];ring

end NLARootBatch.Proxy
end
