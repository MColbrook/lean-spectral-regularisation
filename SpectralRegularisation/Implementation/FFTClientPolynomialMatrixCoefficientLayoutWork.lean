module

/- Attributed source port of PolynomialMatrixCoefficientLayoutWork; original pinned source SHA256 0390746426f0560a3679d38393ef70c35b1e8ced3f50fba942c6045c3f4f040a. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialMatrixCoefficientDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialMatrixCoefficientLayout
open DeterministicSpectralRegularisation
open NLAFFTClientPolynomialMatrixCoefficientData NLAFFTClientPolynomialMatrixCoefficientAlgebra

theorem values_end_before_nodes (B k N ob : ℕ)
    (ho : ob=leftBase B k N ∨ ob=rightBase B k N) :
    ob+2*(k*k)*samples N ≤ nodeBase B k N := by
  rcases ho with rfl|rfl <;>
    simp only [nodeBase,coefficientBase,productBase,rightBase,leftBase,tableWords,Nat.mul_assoc] <;> omega

theorem evaluation_inputs (B k N cb ob : ℕ) (p : ℕ → Polynomial ℂ) (s : MachineState)
    (hBefore : cb+2*(k*k)*N ≤ B) (ho : ob=leftBase B k N ∨ ob=rightBase B k N)
    (hd : ∀ entry<k*k, (p entry).degree<(N:WithBot ℕ))
    (hc : NLAFFTClientPolynomialArrayEvaluationData.Coefficients s.memory cb (k*k) N p) :
    NLAFFTClientPolynomialArrayEvaluationInvariant.Inputs (k*k) N (samples N) cb ob
      (nodeBase B k N) (scalarArena B k N) p s := by
  have hb := table_bases_ge B k N
  have hob : B ≤ ob := by rcases ho with rfl|rfl <;> omega
  exact ⟨hd,hc,hBefore.trans hb.2.2.2.2.1,values_end_before_nodes B k N ob ho,
    Or.inl (hBefore.trans hob),le_rfl⟩

theorem entry_bound (k : ℕ) (i j : Fin k) : i.val*k+j.val<k*k := by
  have h := Nat.mul_le_mul_right k (show i.val+1 ≤ k by omega)
  nlinarith [i.isLt,j.isLt]

theorem pointMatrix_eval (memory : ℕ → ℝ) (base k L t : ℕ)
    (A : ℕ → ℕ → Polynomial ℂ) (ht : t<L)
    (hv : NLAFFTClientPolynomialArrayEvaluationData.Values memory base (k*k) L (flatPolynomial A k)) :
    NLAPolynomialMatrixPointLayout.pointMatrix memory base k L t=evalMatrix A k (t:ℂ) := by
  ext i j
  have h := hv (i.val*k+j.val) (entry_bound k i j) t ht
  rw [flatPolynomial_entry A k i j i.isLt j.isLt] at h
  exact h

theorem product_word (memory : ℕ → ℝ) (output k t : ℕ) (i j : Fin k) :
    NLAMatrixMemoryRefinement.readMatrix memory (NLAPolynomialMatrixPointLayout.pointBase output k t) k i j=
      NLAPolynomialDegree.readComplex memory output (t*(k*k)+(i.val*k+j.val)) := by
  have h : output+2*(k*k)*t+2*(i.val*k+j.val)=output+2*(t*(k*k)+(i.val*k+j.val)) := by ring
  have hIndex : k*i.val+j.val=i.val*k+j.val := by ring
  apply Complex.ext <;>
    simp only [NLAMatrixMemoryRefinement.readMatrix,NLAPolynomialMatrixPointLayout.pointBase,
      NLAMatrixBlockGather.complexWord,NLAPolynomialDegree.readComplex,hIndex,h]

theorem product_values (memory : ℕ → ℝ) (output k L : ℕ)
    (A B : ℕ → ℕ → Polynomial ℂ)
    (hp : ∀ t<L, NLAMatrixMemoryRefinement.readMatrix memory
      (NLAPolynomialMatrixPointLayout.pointBase output k t) k=
        evalMatrix A k (t:ℂ)*evalMatrix B k (t:ℂ)) :
    NLAFFTClientPolynomialArrayInterpolationReconstruct.Values memory output (k*k) L
      (flatPolynomial (productPolynomial A B k) k) := by
  intro entry he t ht
  obtain ⟨hi,hj⟩ := flat_indices k entry he
  let i : Fin k := ⟨entry/k,hi⟩
  let j : Fin k := ⟨entry%k,hj⟩
  have hEntry : i.val*k+j.val=entry := by
    dsimp only [i,j]
    nlinarith [Nat.div_add_mod entry k]
  have h := congrFun (congrFun (hp t ht) i) j
  rw [product_word,←product_eval A B k i j (t:ℂ),hEntry] at h
  exact h

end NLAFFTClientPolynomialMatrixCoefficientLayout
