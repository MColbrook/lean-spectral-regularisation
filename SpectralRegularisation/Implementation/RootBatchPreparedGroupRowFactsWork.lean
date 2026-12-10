module

public import SpectralRegularisation.Implementation.RootBatchFourPackedComponentsWork
public import SpectralRegularisation.Implementation.RootBatchActualGroupSweepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANodewiseQuotient

structure OriginalNumeratorRows (a : MachineState) (rows w : ℕ) (mat : Bool→ℕ→ℕ→ℝ) (z : ℂ) (poles : ℕ→ℂ) : Prop where
  node : complexWord a.memory (a.indices 132750)=z
  nodeSpan : a.indices 132750+2≤a.indices 31
  polesRead : ∀ j<rows,complexWord a.memory (poleRowAddr (rowSnapshot a j))=poles j
  polesSpan : ∀ j<rows,poleRowAddr (rowSnapshot a j)+2≤a.indices 31
  matrixSpan : ∀ i<rows,∀ j<a.indices 132755,exactRowAddr (rowSnapshot a i)+2*j+2≤a.indices 31
  vectorSpan : ∀ j<a.indices 132755,a.indices 132756+2*(a.indices 132757*j)+2≤a.indices 31
  sameNumerator : ∀ i<rows,nearRowSum (rowSnapshot a i)=trueComplexProduct a w mat i

theorem supplied_group_row {a c : MachineState} {N b rows w : ℕ} {mat : Bool→ℕ→ℕ→ℝ} {z : ℂ} {poles : ℕ→ℂ}
    (desc : GroupPrecision a N b rows w) (src : OriginalNumeratorRows a rows w mat z poles) (h : GroupFrame a c)
    (front : c.indices 31=a.indices 31+4*(w+rows))
    (words : ∀ (k : Fin 4) (i : ℕ),i<rows →
        |c.memory (a.indices 31+k.val*(w+rows)+w+i)-componentValue a w mat i k|≤rowTolerance N b)
    (i : ℕ) (hi : i<rows) :
    RawRowInputs (rowSnapshot c i) (N:ℝ) (groupScale b) z (poles i) (trueComplexProduct a w mat i) (componentValue a w mat i) := by
  let q:=rowSnapshot c i
  let old:=rowSnapshot a i
  have ix (j : ℕ) (hj : 132700 ≤ j) : q.indices j=old.indices j:=by
    by_cases eq : j=132752
    · subst j;simp [q,old,rowSnapshot]
    · simpa [q,old,rowSnapshot,Function.update_of_ne eq] using h.ix j hj
  have ix0 (j : ℕ) (hj : 132700 ≤ j) (diff : j≠132752) : q.indices j=a.indices j:=by
    simpa [q,rowSnapshot,Function.update_of_ne diff] using h.ix j hj
  have top : q.indices 31=c.indices 31:=by simp [q,rowSnapshot]
  have index : q.indices 132752=i:=by simp [q,rowSnapshot]
  have width : q.indices 132700=w:=(ix0 _ (by decide) (by decide)).trans desc.count
  have height : q.indices 132701=rows:=(ix0 _ (by decide) (by decide)).trans desc.height
  have pole : poleRowAddr q=poleRowAddr old:=by unfold poleRowAddr;rw [ix _ (by decide),ix 132752 (by decide)]
  have address (k : ℕ) : farProductAddr q k=a.indices 31+k*(w+rows)+w+i:=by
    unfold farProductAddr farRowBase;rw [top,front,width,height,index,Nat.add_sub_cancel];omega
  have raw : exactRowAddr q=exactRowAddr old:=by
    simp only [exactRowAddr,ix 132754 (by decide),ix 132752 (by decide),ix 132755 (by decide)]
  have count:=ix0 132755 (by decide) (by decide)
  have vec:=ix0 132756 (by decide) (by decide)
  have stride:=ix0 132757 (by decide) (by decide)
  have nn:=ix0 132750 (by decide) (by decide)
  have cp (j : ℕ) (s : j+2≤a.indices 31) : complexWord q.memory j=complexWord a.memory j:=by
    apply Complex.ext
    · exact h.old j (by omega)
    · exact h.old (j+1) (by omega)
  change RawRowInputs q _ _ _ _ _ _
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,components_eq_complex ..⟩
  · rw [nn,cp _ src.nodeSpan];exact src.node
  · rw [pole,cp _ (src.polesSpan i hi)];exact src.polesRead i hi
  · rw [nn,top];exact src.nodeSpan.trans h.frontier
  · rw [pole,top];exact (src.polesSpan i hi).trans h.frontier
  · intro k;rw [address,top,front]
    have le : k.val*(w+rows)+ (w+rows) ≤4*(w+rows):=by
      rw [←Nat.succ_mul];exact Nat.mul_le_mul_right _ k.isLt
    omega
  · intro j hj;rw [raw,top];exact (src.matrixSpan i hi j (count ▸ hj)).trans h.frontier
  · intro j hj;rw [vec,stride,top];exact (src.vectorSpan j (count ▸ hj)).trans h.frontier
  · intro k;rw [address];exact words k i hi
  · rw [←src.sameNumerator i hi]
    change nearRowSum q=nearRowSum old
    unfold nearRowSum
    have oc : old.indices 132755=a.indices 132755:=by simp [old,rowSnapshot]
    have ov : old.indices 132756=a.indices 132756:=by simp [old,rowSnapshot]
    have os : old.indices 132757=a.indices 132757:=by simp [old,rowSnapshot]
    rw [count,oc,raw,vec,ov,stride,os];apply Finset.sum_congr rfl
    intro j hj
    change NLAPolynomialDegree.readComplex c.memory _ j*NLAPolynomialDegree.readComplex c.memory _ _=_
    rw [NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ h.old (src.matrixSpan i hi j (Finset.mem_range.mp hj)),
      NLALocalIterationMixedMomentGeometry.complex_prefix _ _ _ _ _ h.old (src.vectorSpan j (Finset.mem_range.mp hj))]
    rfl
end NLARootBatch.Packed
end
