module

public import SpectralRegularisation.Implementation.RootBatchReferenceAcceptedCellsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCellReciprocalWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 17000
namespace NLARootBatch.MomentGeometry
open scoped BigOperators

def sourceDot {d r:ℕ} (U:Fin d→Fin r→ℂ) (c:Fin r→ℂ) (i:Fin d):ℂ:=∑ a,U i a*c a
def lowCoordinate {d r:ℕ} (x:Fin d→ℂ) (U:Fin d→Fin r→ℂ) (c:Fin r→ℂ) (z:ℂ) (i:Fin d):ℂ:=
  sourceDot U c i/(z-x i)

def cellFeature {d r:ℕ} (x:Fin d→ℂ) (U:Fin d→Fin r→ℂ) (h:ℕ) (I:GridKey)
    (a:Fin r) (j:ℕ) (i:Fin d):ℂ:=if sourceKey (cellWidth h) (x i)=I then
      U i a*((x i-cellCenter (cellWidth h) I)/(cellWidth h:ℂ))^j else 0

def cellCoefficient {r:ℕ} (c:Fin r→ℂ) (z:ℂ) (h:ℕ) (I:GridKey) (a:Fin r) (j:ℕ):ℂ:=
  c a*((cellWidth h:ℂ)/(z-cellCenter (cellWidth h) I))^j/(z-cellCenter (cellWidth h) I)

theorem feature_on_cell {d r:ℕ} (x:Fin d→ℂ) (U:Fin d→Fin r→ℂ) (c:Fin r→ℂ)
    (z:ℂ) (h:ℕ) (I:GridKey) (s:ℕ) (i:Fin d):
    (∑ a:Fin r,∑ j∈Finset.range s,cellFeature x U h I a j i*cellCoefficient c z h I a j)=
    if sourceKey (cellWidth h) (x i)=I then sourceDot U c i*reciprocalSum z (x i) (cellCenter (cellWidth h) I) (cellWidth h) s else 0:=by
  classical
  by_cases atCell:sourceKey (cellWidth h) (x i)=I
  · simp only [atCell,ite_true,cellFeature,cellCoefficient,sourceDot,reciprocalSum,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j _;ring
  · simp [cellFeature,atCell]

def levelExpansion {d r:ℕ} (x:Fin d→ℂ) (U:Fin d→Fin r→ℂ) (c:Fin r→ℂ)
    (z:ℂ) (T h s:ℕ) (i:Fin d):ℂ:=∑ I∈acceptedKeys x z T h,∑ a:Fin r,∑ j∈Finset.range s,
      cellFeature x U h I a j i*cellCoefficient c z h I a j

theorem level_expansion_eq {d r:ℕ} (x:Fin d→ℂ) (U:Fin d→Fin r→ℂ) (c:Fin r→ℂ)
    (z:ℂ) (T h s:ℕ) (i:Fin d):levelExpansion x U c z T h s i=
    if firstFar z (x i) T=some h then sourceDot U c i*reciprocalSum z (x i)
      (cellCenter (cellWidth h) (sourceKey (cellWidth h) (x i))) (cellWidth h) s else 0:=by
  classical
  unfold levelExpansion
  simp_rw [feature_on_cell]
  rw [Finset.sum_ite_eq]
  simp only [accepted_key_iff]

def expandedCoordinate {d r:ℕ} (x:Fin d→ℂ) (U:Fin d→Fin r→ℂ) (c:Fin r→ℂ)
    (z:ℂ) (T s:ℕ) (i:Fin d):ℂ:=
  (if firstFar z (x i) T=none then lowCoordinate x U c z i else 0)+
    ∑ h∈Finset.range (T+1),levelExpansion x U c z T h s i

theorem expanded_coordinate_error {d r:ℕ} (x:Fin d→ℂ) (U:Fin d→Fin r→ℂ) (c:Fin r→ℂ)
    (z:ℂ) (T s:ℕ) (i:Fin d):‖lowCoordinate x U c z i-expandedCoordinate x U c z T s i‖≤
      (1/8:ℝ)^s*‖lowCoordinate x U c z i‖:=by
  classical
  unfold expandedCoordinate
  simp_rw [level_expansion_eq]
  cases eq:firstFar z (x i) T with
  | none=>simp
  | some k=>
    have info:=first_far_some eq
    have hk:k<T+1:=by omega
    simp only [reduceCtorEq,ite_false,zero_add,Option.some.injEq,Finset.sum_ite_eq,Finset.mem_range,hk,ite_true]
    exact reciprocal_cell_error (cell_width_positive k) (source_inside_disk _ _ (cell_width_positive k)) info.2.1 s

end NLARootBatch.MomentGeometry
end
