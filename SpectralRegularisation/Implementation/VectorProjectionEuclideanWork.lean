module

public import SpectralRegularisation.Implementation.VectorProjectionRootWork
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorProjectionEuclidean
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAVectorProjectionMath
open NLAVectorSquaredSumProgram
open scoped BigOperators

def vector (count stride source : ℕ) (memory : ℕ → ℝ) : EuclideanSpace ℂ (Fin count) :=
  WithLp.toLp 2 (fun i : Fin count => readComplex memory source (stride*i.val))

theorem value_norm (count stride source : ℕ) (memory : ℕ → ℝ) :
    value count stride source memory=‖vector count stride source memory‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold value
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Complex.sq_norm]
  simp [vector,readComplex,Complex.normSq_mk,Nat.mul_assoc,pow_two]

theorem dot_inner (count u reference : ℕ) (memory : ℕ → ℝ) :
    dot count u reference memory=
      inner ℂ (vector count 1 u memory) (vector count 1 reference memory) := by
  rw [PiLp.inner_apply]
  unfold dot
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  simp [vector,RCLike.inner_apply',mul_comm]

theorem coefficient_inner (count u reference : ℕ) (memory : ℕ → ℝ) :
    coefficient count u reference memory=
      inner ℂ (vector count 1 u memory) (vector count 1 reference memory)/
        ((‖vector count 1 u memory‖^2:ℝ):ℂ) := by
  unfold coefficient
  rw [dot_inner,value_norm]

theorem projection_vector (count u reference residual : ℕ) (initial final : MachineState)
    (h : NLAVectorProjectionRoot.Result count u reference residual initial final) :
    vector count 1 residual final.memory=vector count 1 residual initial.memory-
      coefficient count u reference initial.memory • vector count 1 u initial.memory := by
  apply PiLp.ext
  intro i
  simpa [vector] using h.words i.val i.is_lt

theorem rescaling_vector (count stride source destination : ℕ)
    (initial final : MachineState) (scalar : ℂ)
    (h : ∀ j<count,readComplex final.memory destination j=
      readComplex initial.memory source (stride*j)/scalar) :
    vector count 1 destination final.memory=
      scalar⁻¹ • vector count stride source initial.memory := by
  apply PiLp.ext
  intro i
  simpa [vector,div_eq_mul_inv,mul_comm] using h i.val i.is_lt

end NLAVectorProjectionEuclidean
end
