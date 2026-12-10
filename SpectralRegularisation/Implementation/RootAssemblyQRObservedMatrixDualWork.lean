module

public import SpectralRegularisation.Implementation.RootAssemblyQRScaledMatrixDualWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedDualBudgetWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedColumnNormWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix WithLp DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootRecurrentSelector NLAIndividualReferenceSelector NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups
open scoped Matrix.Norms.L2Operator

def leftScale {n:ℕ} (W:CMatrix n) (i:Fin n):ℝ:=(2:ℝ)^NLARootRealDyadicCount.ceiling (rowLength W i)

def observedSource {n:ℕ} (left:Bool) (X W:CMatrix n) (i:Fin n):EuclideanSpace ℂ (Fin n):=
  if left then adjointScaledColumn W (leftScale W) i else sourceColumn X i

def observedDual {n:ℕ} (left:Bool) (X W:CMatrix n) (i:Fin n):EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ:=
  if left then adjointScaledDual X (leftScale W) i else matrixRowDual W i

/-- Actual sorted physical precisions, both normalized reference bases,
and the biorthogonal functionals for their very same matrix and labels. -/
theorem observed_scaled_duals {p:Parameters} {A base:CMatrix p.n} {k:ℕ} {s ready f:MachineState}
    (obs:RoundObservation p A base k s ready f) (flag:f.indices 114016=2) (left:Bool):
    let X:=physicalX p.n s
    let W:=physicalW p.n s
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let e:=sortedPermutation levels
    let bits:=fun i=>2^orderedLevel levels i
    Antitone bits ∧ (∀ i j,observedDual left X W (e i) (observedSource left X W (e j))=if i=j then 1 else 0) ∧
    (∀ i,‖observedDual left X W (e i)‖≤((2^(bits i):ℕ):ℝ)):=by
  intro X W levels e bits
  obtain ⟨order,bounds⟩:=sorted_dual_bounds obs flag
  refine ⟨order,?_⟩
  cases left
  · refine ⟨?_,?_⟩
    · intro i j
      change matrixRowDual W (e i) (sourceColumn X (e j))=_
      rw [matrix_row_evaluation,show W*X=1 from obs.left_inverse,Matrix.one_apply]
      simp [e]
    · intro i
      change ‖matrixRowDual W (e i)‖≤_
      rw [unscaled_row_norm]
      exact (bounds i).1
  · have result:=scaled_matrix_duals X W e (leftScale W) (fun i=>by unfold leftScale;positivity) obs.left_inverse
    refine ⟨result.1,?_⟩
    intro i
    change ‖adjointScaledDual X (leftScale W) (e i)‖≤_
    rw [result.2]
    exact (bounds i).2

theorem sorted_qr_input_eq {n:ℕ} (left:Bool) (levels:Fin n→ℕ) (s:MachineState) (i:Fin n) (f:MachineState)
    (h:Column left levels s i f):
    qrInput n f=observedSource left (physicalX n s) (physicalW n s) (sortedPermutation levels i):=by
  ext j
  change NLAPolynomialDegree.readComplex f.memory (f.indices 178120) j.val=_
  rw [h.words]
  cases left
  · rfl
  · simpa only [if_true,observedSource,leftScale] using (scaled_column_entry (physicalW n s) (leftScale (physicalW n s)) (sortedPermutation levels i) j).symm
end NLARootMixedQR
end
