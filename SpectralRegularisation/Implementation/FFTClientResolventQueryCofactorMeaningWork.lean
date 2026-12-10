module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryCofactorMeaningWork; original source SHA256
2456d4e70eaa0378a2dedb17eac70a3fc8f3e490fab5c74d632baa3acf9f5c5f. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryCofactorGeometryWork
public import SpectralRegularisation.Implementation.FFTClientResolventQueryProductAlgebraWork
public import SpectralRegularisation.Implementation.SelectedCofactorBatchInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryCofactorMeaning
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAFFTClientResolventQueryProductAlgebra NLASelectedCofactorBatchMeaning
open NLASelectedCofactorBatchInvariant NLASelectedCofactorBatchLayout

def smallMatrix (onLeft : Bool) (n k p queries lambda K L R node : ℕ)
    (memory : ℕ→ℝ) : CMatrix k := fun row col =>
  (if row.val=col.val then 1 else 0)-
    pencilValue onLeft n k p queries lambda K L R row.val col.val node memory

def SelectedRows (onLeft : Bool) (n k p queries lambda K L R node output : ℕ)
    (original memory : ℕ→ℝ) : Prop :=
  0<k → ∃row col : Fin k,
    maximal (smallMatrix onLeft n k p queries lambda K L R node original).adjugate row col ∧
    (∀i j : Fin k,
      ‖(smallMatrix onLeft n k p queries lambda K L R node original).adjugate i j‖=
        ‖(smallMatrix onLeft n k p queries lambda K L R node original).adjugate row col‖ →
          row.val*k+col.val ≤ i.val*k+j.val) ∧
    (∀i : Fin k,readComplex memory output (node*k+i.val)=
      selectedValue onLeft (smallMatrix onLeft n k p queries lambda K L R node original).adjugate row col i)

def selectedIndex (onLeft : Bool) (count k node i : ℕ) : ℕ :=
  if onLeft then i*count+node else node*k+i

def SelectedVectors (onLeft : Bool) (n k p count queries lambda K L R node output : ℕ)
    (original memory : ℕ→ℝ) : Prop :=
  0<k → ∃row col : Fin k,
    maximal (smallMatrix onLeft n k p queries lambda K L R node original).adjugate row col ∧
    (∀i j : Fin k,
      ‖(smallMatrix onLeft n k p queries lambda K L R node original).adjugate i j‖=
        ‖(smallMatrix onLeft n k p queries lambda K L R node original).adjugate row col‖ →
          row.val*k+col.val ≤ i.val*k+j.val) ∧
    (∀i : Fin k,readComplex memory output (selectedIndex onLeft count k node i.val)=
      selectedValue onLeft (smallMatrix onLeft n k p queries lambda K L R node original).adjugate row col i)

theorem nodeMatrix_eq (onLeft : Bool) (n k p count queries lambda K L R T node : ℕ)
    (original tableMemory : ℕ→ℝ) (hn : node<count)
    (ht : ∀row,row<k → ∀col,col<k → ∀j,j<count →
      readComplex tableMemory T (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row col j)=
        (if row=col then 1 else 0)-pencilValue onLeft n k p queries lambda K L R row col j original) :
    nodeMatrix k T node tableMemory=smallMatrix onLeft n k p queries lambda K L R node original := by
  ext row col
  change NLAAdjugateMinorAlgebra.readComplex tableMemory (matrixBase k T node)
    (row.val*k+col.val)=_
  rw [readComplex_polynomial,read_block]
  exact ht row.val row.isLt col.val col.isLt node hn


theorem selectedRows_of_certified (onLeft : Bool) (n k p queries lambda K L R T node output : ℕ)
    (original tableMemory memory : ℕ→ℝ)
    (hMatrix : nodeMatrix k T node tableMemory=smallMatrix onLeft n k p queries lambda K L R node original)
    (h : Certified onLeft k T output node tableMemory memory) :
    SelectedRows onLeft n k p queries lambda K L R node output original memory := by
  unfold Certified at h
  unfold SelectedRows
  simpa only [hMatrix] using h

theorem selectedVectors_of_rows (onLeft : Bool) (n k p count queries lambda K L R node rows vectors : ℕ)
    (original memory final : ℕ→ℝ)
    (hRows : SelectedRows onLeft n k p queries lambda K L R node rows original memory)
    (hWords : ∀i : Fin k,readComplex final vectors (selectedIndex onLeft count k node i.val)=
      readComplex memory rows (node*k+i.val)) :
    SelectedVectors onLeft n k p count queries lambda K L R node vectors original final := by
  intro hk
  obtain ⟨row,col,hmax,hfirst,hvalues⟩:=hRows hk
  exact ⟨row,col,hmax,hfirst,fun i=>(hWords i).trans (hvalues i)⟩

theorem rows_preserved (onLeft : Bool) (n k p queries lambda K L R node output : ℕ)
    (original memory final : ℕ→ℝ)
    (h : SelectedRows onLeft n k p queries lambda K L R node output original memory)
    (hm : ∀i : Fin k,readComplex final output (node*k+i.val)=readComplex memory output (node*k+i.val)) :
    SelectedRows onLeft n k p queries lambda K L R node output original final := by
  intro hk
  obtain ⟨row,col,hmax,hfirst,hvalues⟩:=h hk
  exact ⟨row,col,hmax,hfirst,fun i=>(hm i).trans (hvalues i)⟩

end NLAFFTClientResolventQueryCofactorMeaning
