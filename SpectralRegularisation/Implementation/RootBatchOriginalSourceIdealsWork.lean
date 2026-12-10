module

public import SpectralRegularisation.Implementation.RootBatchScaledLeftSourceWork
public import SpectralRegularisation.Implementation.RootBatchPhysicalSourceRowWork
public import SpectralRegularisation.Implementation.RootBatchGatherTrueMassWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.Packed
open Matrix NLAResolventVectorAlgebra NLAResolventVectorDerivatives NLAResolventTrueVectors NLAResolventVectorAccuracy
open NLARootBatch.Gather
def qrSourceColumn {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) : EuclideanSpace ℂ (Fin n):=
  WithLp.toLp 2 (fun i=>X i j)
def plainColumn {n : ℕ} (X : Matrix (Fin n) (Fin 1) ℂ) : EuclideanSpace ℂ (Fin n):=WithLp.toLp 2 (fun i=>X i 0)
/-- Permuting the source column and its coordinate together preserves the
normalized matrix-vector product represented by the selected row. -/
theorem source_expansion {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (c : Matrix (Fin n) (Fin 1) ℂ)
    (perm : Equiv.Perm (Fin n)) (scale : ℂ) :
    (∑ j : Fin n,(scale*c (perm j) 0) • qrSourceColumn X (perm j))=scale • plainColumn (X*c):=by
  classical
  rw [show (∑ j : Fin n,(scale*c (perm j) 0) • qrSourceColumn X (perm j))=
    ∑ j : Fin n,(scale*c j 0) • qrSourceColumn X j from Equiv.sum_comp perm (fun j=>(scale*c j 0) • qrSourceColumn X j)]
  ext i
  have coord (I : Finset (Fin n)) :
      (∑ j ∈ I,(scale*c j 0) • qrSourceColumn X j) i=∑ j ∈ I,scale*c j 0*X i j:=by
    induction I using Finset.induction_on with
    | empty => simp
    | insert x I hx ih => rw [Finset.sum_insert hx,Finset.sum_insert hx,PiLp.add_apply,ih];rfl
  rw [coord]
  change _=scale*((X*c) i 0)
  rw [Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _;ring
def originalRightCofactorCoordinates {n r s : ℕ} (D : SourceData n r s) (z : ℂ) (j : Fin r) :=
  NLAResolventVectorAlgebra.resolvent D.eigenvals z*D.Q*adjugateColumn (rightSmall D.eigenvals z D.Q D.F D.S) j
def normalizedLeftBasis {n r s : ℕ} (D : SourceData n r s) (d : Fin n→ℝ):=D.W₀ᴴ*Matrix.diagonal (fun j=>(d j:ℂ))
def originalLeftCofactorCoordinates {n r s : ℕ} (D : SourceData n r s) (z : ℂ) (j : Fin s) (d : Fin n→ℝ):=
  NLAResolventVectorAlgebra.resolvent (fun t=>star (D.eigenvals t)) (star z)*
    (Matrix.diagonal (fun t=>(d t:ℂ)⁻¹)*D.S)*(adjugateRow (leftSmall D.eigenvals z D.Q D.F D.S) j)ᴴ
theorem PaperRow.right_source {n r s : ℕ} (p : PaperRow n) (D : SourceData n r s) (z : ℂ) (j : Fin r)
    (perm : Equiv.Perm (Fin n)) (P : ℝ)
    (orig : ∀ i,p.original i=qrSourceColumn D.X₀ (perm i))
    (coord : ∀ i,p.coordinates i=((P⁻¹:ℝ):ℂ)*originalRightCofactorCoordinates D z j (perm i) 0) :
    p.ideal=((P⁻¹:ℝ):ℂ) • plainColumn (sourceRight D z j):=by
  unfold PaperRow.ideal;simp_rw [orig,coord]
  exact source_expansion _ _ perm _
theorem PaperRow.left_source {n r s : ℕ} (p : PaperRow n) (D : SourceData n r s) (z : ℂ) (j : Fin s)
    (d : Fin n→ℝ) (pos : ∀ i,0<d i) (perm : Equiv.Perm (Fin n)) (P : ℝ)
    (orig : ∀ i,p.original i=qrSourceColumn (normalizedLeftBasis D d) (perm i))
    (coord : ∀ i,p.coordinates i=((P⁻¹:ℝ):ℂ)*originalLeftCofactorCoordinates D z j d (perm i) 0) :
    p.ideal=((P⁻¹:ℝ):ℂ) • rowVec (sourceLeft D z j):=by
  unfold PaperRow.ideal;simp_rw [orig,coord];rw [source_expansion]
  have eq : normalizedLeftBasis D d*originalLeftCofactorCoordinates D z j d=(sourceLeft D z j)ᴴ:=
    scaled_left_selected_direction D z j d pos
  rw [eq];rfl
end NLARootBatch.Packed
end
