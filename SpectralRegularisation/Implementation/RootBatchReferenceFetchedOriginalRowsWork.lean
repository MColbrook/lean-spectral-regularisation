module

public import SpectralRegularisation.Implementation.RootBatchReferenceFetchAllSourceFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 28000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.TriangularPreparation NLANodewiseQuotient

/-- Transport source_group_rows to the actual decoded descriptor. The node
and compact width are the two target-specific inputs outside these fields. -/
theorem LoadedReferenceFields.original_rows {n r l start rows b d matrix poles q : ℕ} {left : Bool}
    {D : SourceData n r l} {levels : Fin n→ℕ} {U : ℕ→ℕ→ℂ} {src image f : MachineState} {rc rb : Bool→ℕ}
    (data : LoadedReferenceFields rows b d q image f rc rb)
    (cf : FactoredNumerator left D levels start rows matrix poles b q U src image)
    (inside : start+rows≤n) (mem : f.memory=image.memory) (top : image.indices 31≤f.indices 31)
    (width : f.indices 143000=numeratorWidth left r l)
    (z : ℂ) (node : complexWord f.memory (f.indices 132750)=z) (span : f.indices 132750+2≤f.indices 31) :
    SourceGroupRows f rows q (fun part i k=>complexPlane part (U i k)) z (groupPole left D levels start) ∧
    f.indices 132780+2*f.indices 143000*f.indices 143000≤f.indices 31 ∧ q≤f.indices 143000 := by
  have pole : f.indices 132751=image.indices 132751:=data.natData (7,132751) (by decide)
  have raw : f.indices 132754=image.indices 132754:=data.natData (8,132754) (by decide)
  have factor : f.indices 132780=image.indices 132780:=data.natData (9,132780) (by decide)
  refine ⟨⟨node,span,?_,?_,?_,?_⟩,?_,?_⟩
  · intro j hj;have limit : start+j<n:=by omega
    rw [pole,cf.pole_ptr,mem,groupPole,dif_pos limit]
    exact cf.raw.nodes j hj ⟨start+j,limit⟩ rfl
  · intro j hj;rw [pole,cf.pole_ptr];have sp:=cf.pole_span;omega
  · intro i hi j hj;rw [raw,cf.source_ptr,width];rw [width] at hj
    have bound : (i+1)*numeratorWidth left r l≤rows*numeratorWidth left r l:=Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul,one_mul] at bound
    have limit:=cf.exceptional_span;rw [Nat.mul_assoc];omega
  · intro i hi j hj;rw [width] at hj;rw [raw,cf.source_ptr,width,mem]
    have same : NLAPolynomialDegree.readComplex image.memory (matrix+2*i*numeratorWidth left r l) j=
        NLAPolynomialDegree.readComplex image.memory matrix (i*numeratorWidth left r l+j):=by
      unfold NLAPolynomialDegree.readComplex;congr 2 <;> ring
    rw [same,cf.factors i hi j hj];apply Finset.sum_congr rfl;intro k _
    simp only [thinFactorWord,factor,width,mem];rfl
  · rw [factor,width];exact cf.thin_span.trans top
  · rw [width];exact cf.small.trans (min_le_right ..)
end NLARootBatch.ReferenceTransport
end
