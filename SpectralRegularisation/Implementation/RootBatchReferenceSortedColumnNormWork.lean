module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedColumnWork
public import SpectralRegularisation.Implementation.RootBatchReferenceActualDualScalesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.PrecisionGroups WithLp
open scoped BigOperators Matrix.Norms.L2Operator
def qrInput (n:ℕ) (f:MachineState) : EuclideanSpace ℂ (Fin n) :=
  toLp 2 (fun j=>NLAPolynomialDegree.readComplex f.memory (f.indices 178120) j.val)

theorem left_source_length {n:ℕ} (W:CMatrix n) (i:Fin n) (a:ℝ) (pos:0<a)
    (x:EuclideanSpace ℂ (Fin n)) (words:∀ j,x j=star (W i j)/(a:ℂ)) :
    ‖x‖=rowLength W i/a := by
  apply (sq_eq_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) pos.le)).mp
  rw [div_pow]
  simp only [rowLength,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp]
  simp_rw [words,norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,div_pow]
  rw [Finset.sum_div]

/-- The physically materialized input meets the two-pass QR norm premise,
for either the stored X column or the independently normalized Wᴴ column. -/
theorem physical_column_norm {p:Parameters} {A base:CMatrix p.n} {k:ℕ}
    {b ready sel s f:MachineState} (obs:RoundObservation p A base k b ready sel)
    (left:Bool) (levels:Fin p.n→ℕ) (i:Fin p.n) (h:Column left levels s i f)
    (X:physicalX p.n s=physicalX p.n b) (W:physicalW p.n s=physicalW p.n b) :
    (1/2:ℝ)≤‖qrInput p.n f‖ ∧ ‖qrInput p.n f‖≤1 := by
  let orig:=sortedPermutation levels i
  have both:=actual_dual_scales obs orig
  cases left
  · have vector : qrInput p.n f=toLp 2 (fun j:Fin p.n => physicalX p.n b j orig):=by
      ext j
      change NLAPolynomialDegree.readComplex f.memory (f.indices 178120) j.val=_
      simpa only [Bool.false_eq_true,if_false,X,orig] using h.words j
    rw [vector]
    exact ⟨both.1,both.2.1⟩
  · let a:=(2:ℝ)^NLARootRealDyadicCount.ceiling (rowLength (physicalW p.n b) orig)
    have eq:=left_source_length (physicalW p.n b) orig a (by dsimp [a];positivity) (qrInput p.n f) (by
      intro j
      change NLAPolynomialDegree.readComplex f.memory (f.indices 178120) j.val=_
      simpa only [if_true,W,a,orig] using h.words j)
    rw [eq]
    exact ⟨both.2.2.1,both.2.2.2.1⟩
end NLARootBatch.ReferenceTransport
end
