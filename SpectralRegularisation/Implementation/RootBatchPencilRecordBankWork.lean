module

public import SpectralRegularisation.Implementation.RootBatchPencilHistoryWork
public import SpectralRegularisation.Implementation.RootBatchStarterSourceWork
public import SpectralRegularisation.Implementation.StridedRowCopyExecutionWork

@[expose] public section

/-! A starter record can precede the pending log. Its nominal fields
are unused. In this layout all k+1 coordinate records are accessed through
one affine stride, including the starter at index zero. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootLocalStagePotential
  NLAStridedRowCopyData

def initialTerm {n : ℕ} (D : SourceData n 1 1) (u v : Fin n→ℝ) : Term n :=
  ⟨D.F 0 0,fun j=>D.Q j 0,fun j=>star (D.S j 0),u,v⟩

theorem initial_coordinate {n : ℕ} (D : SourceData n 1 1) (u v : Fin n→ℝ) :
    D.B=D.X₀*(Matrix.diagonal D.eigenvals+coord (initialTerm D u v))*D.W₀ := by
  rw [D.matrix]
  have term : D.Q*D.F*D.Sᴴ=coord (initialTerm D u v):=by
    ext i j;simp [Matrix.mul_apply,coord,initialTerm,rowOuter];ring
  rw [term]

theorem record_shift (n b j : ℕ) : recordBase n (recordBase n b 1) j=recordBase n b (j+1) := by
  unfold recordBase;ring

theorem bank_terms {n b k : ℕ} (mem : ℕ→ℝ) :
    ledgerTerms (storedTerm n b mem) (recordBase n b 1) k mem =
      fun j : Fin (k+1)=>storedTerm n (recordBase n b j.val) mem := by
  funext j
  refine Fin.cases ?_ (fun i=>?_) j
  · simp [ledgerTerms,recordBase]
  · simp [ledgerTerms,record_shift,Fin.val_succ]

theorem copied_complex {h n ss ds source output : ℕ} {a f : ℕ→ℝ}
    (cp : Copied a f ss ds source output h n) (i : Fin h) (j : Fin n) :
    NLAPolynomialDegree.readComplex f output (i.val*ds+j.val)=
      NLAPolynomialDegree.readComplex a source (i.val*ss+j.val) := by
  have r:=cp i.val i.isLt (2*j.val) (by have:=j.isLt;omega)
  have im:=cp i.val i.isLt (2*j.val+1) (by have:=j.isLt;omega)
  unfold NLAPolynomialDegree.readComplex
  apply Complex.ext
  · convert r using 1 <;> congr 1 <;> ring
  · convert im using 1 <;> congr 1 <;> ring

end NLARootBatch.Log
end
