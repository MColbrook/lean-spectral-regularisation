module

public import SpectralRegularisation.Implementation.RootBatchSceneAfterThinWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANodewiseQuotient

def originalTerm (a : MachineState) (left : Bool) (i : ℕ) : ℂ:=
  ∑ j∈Finset.range (a.indices 143000),NLAPolynomialDegree.readComplex a.memory
    (a.indices 132754+2*i*a.indices 143000) j*compactValue a left j

structure SourceGroupRows (a : MachineState) (rows w : ℕ) (mat : Bool→ℕ→ℕ→ℝ) (z : ℂ) (poles : ℕ→ℂ) : Prop where
  node : complexWord a.memory (a.indices 132750)=z
  nodeSpan : a.indices 132750+2≤a.indices 31
  polesRead : ∀ j<rows,complexWord a.memory (a.indices 132751+2*j)=poles j
  polesSpan : ∀ j<rows,a.indices 132751+2*j+2≤a.indices 31
  matrixSpan : ∀ i<rows,∀ j<a.indices 143000,a.indices 132754+2*i*a.indices 143000+2*j+2≤a.indices 31
  factors : ∀ i<rows,∀ j<a.indices 143000,
    NLAPolynomialDegree.readComplex a.memory (a.indices 132754+2*i*a.indices 143000) j=
      ∑ k∈Finset.range w,(⟨mat false i k,mat true i k⟩:ℂ)*thinFactorWord a k j

theorem original_after_transform {a f : MachineState} {t rows w : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (left : Bool) (small : w≤a.indices 143000) (z : ℂ) (poles : ℕ→ℂ) (src : SourceGroupRows a rows w mat z poles)
    (vspan : compactRowBase a left+2*a.indices 143000≤a.indices 31) (ex : execute (groupTransform left) t a=some f)
    (base : f.indices 132711=a.indices 31) (imag : f.indices 132712=a.indices 31+1) (step : f.indices 132704=2)
    (ptr : f.indices 132756=compactRowBase a left) (stride : f.indices 132757=1) (width : f.indices 132755=a.indices 143000)
    (top : f.indices 31=a.indices 31+2*a.indices 143000)
    (formed : ∀ k<a.indices 143000,NLAPolynomialDegree.readComplex f.memory (f.indices 132711) k=transformedCoeff a left k)
    (old : ∀ x,x<a.indices 31 → f.memory x=a.memory x) :
    OriginalNumeratorRows f rows w mat z poles ∧ ∀ i<rows,trueComplexProduct f w mat i=originalTerm a left i := by
  obtain ⟨ix,_⟩:=thin_transform_frame left ex
  have atNode:=ix 132750 (by decide) (by decide)
  have atPole:=ix 132751 (by decide) (by decide)
  have atMatrix:=ix 132754 (by decide) (by decide)
  have pole (j : ℕ) : poleRowAddr (rowSnapshot f j)=a.indices 132751+2*j:=by simp [poleRowAddr,rowSnapshot,atPole]
  have row (i : ℕ) : exactRowAddr (rowSnapshot f i)=a.indices 132754+2*i*a.indices 143000:=by simp [exactRowAddr,rowSnapshot,atMatrix,width]
  have cw (i : ℕ) (span : i+2≤a.indices 31) : complexWord f.memory i=complexWord a.memory i:=by apply Complex.ext <;> apply old <;> omega
  have vec (j : ℕ) (hj : j<a.indices 143000) : NLAPolynomialDegree.readComplex f.memory (compactRowBase a left) j=compactValue a left j := by
    apply NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ old;omega
  have orig (i : ℕ) (hi : i<rows) (j : ℕ) (hj : j<a.indices 143000) :
      NLAPolynomialDegree.readComplex f.memory (exactRowAddr (rowSnapshot f i)) j=
        NLAPolynomialDegree.readComplex a.memory (a.indices 132754+2*i*a.indices 143000) j:=by
    rw [row];exact NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ old (src.matrixSpan i hi j hj)
  have same (i : ℕ) (hi : i<rows) : nearRowSum (rowSnapshot f i)=trueComplexProduct f w mat i := by
    apply original_and_thin_numerators left i w width stride ptr (by omega) step vec
      (fun j hj=>(orig i hi j hj).trans (src.factors i hi j hj)) (fun k hk=>formed k (hk.trans_le small))
  refine ⟨⟨?_,?_,?_,?_,?_,?_,same⟩,?_⟩
  · rw [atNode,cw _ src.nodeSpan];exact src.node
  · rw [atNode,top];exact src.nodeSpan.trans (by omega)
  · intro j hj;rw [pole,cw _ (src.polesSpan j hj)];exact src.polesRead j hj
  · intro j hj;rw [pole,top];exact (src.polesSpan j hj).trans (by omega)
  · intro i hi j hj;rw [row,top];exact (src.matrixSpan i hi j (width ▸ hj)).trans (by omega)
  · intro j hj;rw [ptr,stride,one_mul,top];rw [width] at hj;omega
  · intro i hi;rw [←same i hi];unfold nearRowSum originalTerm
    have len : (rowSnapshot f i).indices 132755=a.indices 143000:=by simp [rowSnapshot,width]
    have v : (rowSnapshot f i).indices 132756=compactRowBase a left:=by simp [rowSnapshot,ptr]
    have st : (rowSnapshot f i).indices 132757=1:=by simp [rowSnapshot,stride]
    rw [len,v,st];apply Finset.sum_congr rfl;intro j hj
    change NLAPolynomialDegree.readComplex f.memory (exactRowAddr (rowSnapshot f i)) j*NLAPolynomialDegree.readComplex f.memory (compactRowBase a left) (1*j)=_
    rw [one_mul,orig i hi j (Finset.mem_range.mp hj),vec j (Finset.mem_range.mp hj)]
end NLARootBatch.Packed
end
