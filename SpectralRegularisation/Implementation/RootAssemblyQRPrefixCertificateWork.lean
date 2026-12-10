module

public import SpectralRegularisation.Implementation.RootAssemblyQRTriangularVectorWork
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix
open scoped Matrix.Norms.L2Operator InnerProduct

def coefficientIndex {n k:ℕ} (h:k≤n) (i:Fin k):Fin n:=⟨i.val,lt_of_lt_of_le i.isLt h⟩
def columnAccuracy (b:ℕ):ℝ:=((2:ℝ)^b)⁻¹
def rebuiltColumn {n k:ℕ} (A:Matrix (Fin n) (Fin k) ℂ) (R:Matrix (Fin k) (Fin k) ℂ) (i:Fin k):
    EuclideanSpace ℂ (Fin n):=WithLp.toLp 2 (fun l=>(A*R) l i)

structure QRPrefix {n k:ℕ} (h:k≤n) (x:Fin n→EuclideanSpace ℂ (Fin n)) (b:Fin n→ℕ)
    (A:Matrix (Fin n) (Fin k) ℂ) (R:Matrix (Fin k) (Fin k) ℂ):Prop where
  upper:R.IsUpperTriangular
  diagonal:∀ i:Fin k,R i i≠0
  gram:∀ i j:Fin k,i≤j → ‖(Aᴴ*A-1:Matrix (Fin k) (Fin k) ℂ) i j‖≤(columnAccuracy (b (coefficientIndex h j)))^2
  reconstruction:∀ i:Fin k,‖rebuiltColumn A R i-x (coefficientIndex h i)‖≤(columnAccuracy (b (coefficientIndex h i)))^8

theorem empty_qr_prefix {n:ℕ} (x:Fin n→EuclideanSpace ℂ (Fin n)) (b:Fin n→ℕ)
    (A:Matrix (Fin n) (Fin 0) ℂ) (R:Matrix (Fin 0) (Fin 0) ℂ):
    QRPrefix (Nat.zero_le n) x b A R:=
  ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩

/-- Appending the actual R coefficients preserves all prior reconstructed columns.
This transfers the individual Gram tolerances under the Fin.castSucc/last split. -/
theorem grow_qr_prefix {n k:ℕ} (next:k<n) (x:Fin n→EuclideanSpace ℂ (Fin n)) (b:Fin n→ℕ)
    (A:Matrix (Fin n) (Fin k) ℂ) (R:Matrix (Fin k) (Fin k) ℂ)
    (q:EuclideanSpace ℂ (Fin n)) (a:EuclideanSpace ℂ (Fin k)) (d:ℝ)
    (old:QRPrefix next.le x b A R) (positive:0<d):
    let j:Fin n:=⟨k,next⟩
    let B:=extendColumns A q
    let T:=extendTriangular R a d
    let tol:Fin k→ℝ:=fun i=>(columnAccuracy (b (coefficientIndex next.le i)))^2
    (∀ i l:Fin (k+1),i≤l → ‖(Bᴴ*B-1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ) i l‖≤
      Fin.snoc (α:=fun _:Fin (k+1)=>ℝ) tol ((columnAccuracy (b j))^2) l) →
    ‖rebuiltColumn B T (Fin.last k)-x j‖≤(columnAccuracy (b j))^8 →
    QRPrefix next x b B T:=by
  intro j B T tol gram err
  refine ⟨extendTriangular_upper R a d old.upper,?_,?_,?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun l=>?_) i
    · simpa [T,extendTriangular] using (show (d:ℂ)≠0 by exact_mod_cast positive.ne')
    · simpa [T,extendTriangular] using old.diagonal l
  · intro i l il
    have out:=gram i l il
    have changeTol:Fin.snoc (α:=fun _:Fin (k+1)=>ℝ) tol ((columnAccuracy (b j))^2) l=
      (columnAccuracy (b (coefficientIndex next l)))^2:=by
      refine Fin.lastCases ?_ (fun u=>?_) l
      · simp [j,coefficientIndex]
      · simp [tol,coefficientIndex]
    exact changeTol ▸ out
  · intro l
    refine Fin.lastCases err (fun i=>?_) l
    have preserve:rebuiltColumn B T i.castSucc=rebuiltColumn A R i:=by
      ext a₀
      exact previous_reconstruction A q R a d a₀ i
    rw [preserve]
    exact old.reconstruction i
end NLARootMixedQR
end
