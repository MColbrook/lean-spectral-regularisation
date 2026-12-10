module

public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalFactorSourceWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFetchAllSourceFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.PrecisionGroups
open NLALocalIterationLowNumeratorFactorization NLALocalIterationLowNumeratorGSData

/-- The action entering the numerical H bound is exactly the ordinary
stored numerator row against the compact coefficient vector. -/
theorem original_cofactor_action {n r l start rows b matrix poles q : ℕ} {left : Bool}
    {D : SourceData n r l} {levels : Fin n→ℕ} {U : ℕ→ℕ→ℂ} {src image f : MachineState}
    (origin : OriginalFactorSource left D levels start rows src)
    (cf : FactoredNumerator left D levels start rows matrix poles b q U src image)
    (rowCount : src.indices 0=rows) (sourceWidth : src.indices 1=numeratorWidth left r l)
    (inside : start+rows≤n) (mem : f.memory=image.memory) (raw : f.indices 132754=matrix)
    (width : f.indices 143000=src.indices 1) (i:Fin (src.indices 0)) :
    matApply (sourceMatrix src) (fun j=>compactValue f left j.val) i=originalTerm f left i.val := by
  have hi : i.val<rows:=i.isLt.trans_eq rowCount
  have inRange : start+i.val<n:=by omega
  let idx:Fin n:=⟨start+i.val,inRange⟩
  have entry (j : ℕ) (hj : j<src.indices 1) :
      NLAPolynomialDegree.readComplex src.memory (src.indices 15) (i.val*src.indices 1+j)=
        NLAPolynomialDegree.readComplex f.memory (f.indices 132754+2*i.val*f.indices 143000) j := by
    rw [width,raw,mem,sourceWidth]
    have small:=hj.trans_eq sourceWidth
    have source:=origin i.val hi idx rfl j small
    have current:=cf.raw.words i.val hi idx rfl j small
    apply source.trans (current.symm.trans ?_)
    unfold NLAPolynomialDegree.readComplex;congr 2 <;> ring
  unfold matApply sourceMatrix originalTerm
  rw [width,←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl;intro j _;rw [entry j.val j.isLt,width]

theorem original_cofactor_coefficient {n r l start rows b d matrix poles q : ℕ} {left : Bool}
    {D : SourceData n r l} {levels : Fin n→ℕ} {U : ℕ→ℕ→ℂ} {src image f : MachineState} {rc rb : Bool→ℕ}
    (origin : OriginalFactorSource left D levels start rows src)
    (cf : FactoredNumerator left D levels start rows matrix poles b q U src image)
    (rowCount : src.indices 0=rows) (sourceWidth : src.indices 1=numeratorWidth left r l)
    (inside : start+rows≤n) (n1 : 1≤n) (mem : f.memory=image.memory)
    (width : f.indices 143000=numeratorWidth left r l) (fields : LoadedReferenceFields rows b d q image f rc rb)
    (z : ℂ) (eigen coordinate : ℕ→ℂ) (action : ∀ i,i<rows → originalTerm f left i=(z-eigen i)*coordinate i)
    (near : ∀ i,i<rows → ‖z-eigen i‖≤4) (bound : ∀ i,i<rows → ‖coordinate i‖≤2*groupScale b) :
    ∀ k,k<q → ‖transformedCoeff f left k‖≤16*(n:ℝ)*groupScale b := by
  have w:=width.trans sourceWidth.symm
  have fmat : f.indices 132754=matrix:=(show f.indices 132754=image.indices 132754 from fields.natData (8,132754) (by decide)).trans cf.source_ptr
  have hptr : f.indices 132780=image.indices 132780:=fields.natData (9,132780) (by decide)
  have h:=cf.conditioned n b n1 (by omega) (fun j=>compactValue f left j.val) z (fun i=>eigen i.val) (fun i=>coordinate i.val)
    (fun i=>(original_cofactor_action origin cf rowCount sourceWidth inside mem fmat w i).trans (action i.val (i.isLt.trans_eq rowCount)))
    (fun i=>near i.val (i.isLt.trans_eq rowCount)) (fun i=>bound i.val (i.isLt.trans_eq rowCount))
  intro k below;have result:=h ⟨k,below⟩
  unfold transformedCoeff;rw [w,hptr]
  rw [←Fin.sum_univ_eq_sum_range]
  simpa only [compactValue,mem] using result
end NLARootBatch.ReferenceTransport
end
