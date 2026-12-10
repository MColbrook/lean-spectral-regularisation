module

public import SpectralRegularisation.Implementation.RootOldPoleArrayMeaningWork
public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsWordFramesWork

@[expose] public section

/-! Ordinary complex word/matrix views for the actual rank-one caller.
The existing flat-index proof is reused with attribution and no repeated
kernel credit. The row direction is never silently conjugated. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualComplexRankOneUpdateMeaning
open Matrix DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAMatrixMemoryRefinement NLAIndividualMatrixVector NLARootOldPoleArrayMeaning

theorem outer_matrix (n base : ℕ) (memory : ℕ→ℝ) (u vrow : Fin n→ℂ)
    (hWords : ∀ i j : Fin n,readComplex memory base (i.val*n+j.val)=u i*vrow j) :
    readMatrix memory base n=Matrix.of (fun i j=>u i*vrow j) := by
  funext i j
  change readComplex memory base (n*i.val+j.val)=u i*vrow j
  simpa only [Nat.mul_comm] using hWords i j

theorem filled_matrix (n base : ℕ) (memory : ℕ→ℝ) (t : ℂ)
    (hWords : ∀ k,k<n*n → readComplex memory base k= -t) :
    readMatrix memory base n=Matrix.of (fun _ _=> -t) := by
  funext i j
  exact hWords _ (by simpa only [Nat.mul_comm] using (flat_index_lt i j))

theorem scaled_matrix (n p f output : ℕ) (before after : ℕ→ℝ) (P : CMatrix n) (t : ℂ)
    (hWords : ∀ k,k<n*n → readComplex after output k=readComplex before p k*readComplex before f k)
    (hP : readMatrix before p n=P)
    (hF : readMatrix before f n=Matrix.of (fun _ _=> -t)) :
    readMatrix after output n= (-t) • P := by
  funext i j
  have hPij : readComplex before p (n*i.val+j.val)=P i j := congrFun (congrFun hP i) j
  have hFij : readComplex before f (n*i.val+j.val)= -t := congrFun (congrFun hF i) j
  change readComplex after output (n*i.val+j.val)= (-t)*P i j
  rw [hWords _ (by simpa only [Nat.mul_comm] using (flat_index_lt i j)),hPij,hFij,mul_comm]

theorem updated_matrix (n b scaled output : ℕ) (before after : ℕ→ℝ) (B P : CMatrix n) (t : ℂ)
    (hWords : ∀ k,k<n*n → readComplex after output k=readComplex before b k-readComplex before scaled k)
    (hB : readMatrix before b n=B) (hScaled : readMatrix before scaled n= (-t) • P) :
    readMatrix after output n=B+t • P := by
  funext i j
  have hBij : readComplex before b (n*i.val+j.val)=B i j := congrFun (congrFun hB i) j
  have hSij : readComplex before scaled (n*i.val+j.val)= (-t)*P i j := congrFun (congrFun hScaled i) j
  change readComplex after output (n*i.val+j.val)=B i j+t*P i j
  rw [hWords _ (by simpa only [Nat.mul_comm] using (flat_index_lt i j)),hBij,hSij]
  ring

theorem scalar_prefix (base frontier : ℕ) (before after : ℕ→ℝ) (hSpan : base+2 ≤ frontier)
    (hMemory : ∀ a,a<frontier → after a=before a) :
    readComplex after base 0=readComplex before base 0 := by
  apply Complex.ext
  · exact hMemory _ (by omega)
  · exact hMemory _ (by omega)

end NLAIndividualComplexRankOneUpdateMeaning
end
