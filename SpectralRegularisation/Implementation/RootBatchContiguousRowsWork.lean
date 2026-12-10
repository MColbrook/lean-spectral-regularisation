module

public import SpectralRegularisation.Implementation.RootBatchCountedEntryWork

@[expose] public section

/-! Expose both selected source vectors as contiguous rows ready for a
linear-time gather. The right source uses the transpose already computed
and charged by the statistics program. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLAResolventVectorAccuracy
  NLARootInitialReferenceController NLAPolynomialDegree

structure ContiguousRows {n : ℕ} (D : SourceData n 1 1) (z : Fin n→ℂ) (f : MachineState) : Prop where
  rightLive : f.indices 113612+2*(n*n)≤f.indices 31
  leftLive : f.indices 113611+2*(n*n)≤f.indices 31
  right : ∀ i j : Fin n,NLAPolynomialDegree.readComplex f.memory (f.indices 113612) (n*i.val+j.val)=
    sourceRight D (z i) 0 j 0
  left : ∀ i j : Fin n,NLAPolynomialDegree.readComplex f.memory (f.indices 113611) (n*i.val+j.val)=
    sourceLeft D (z i) 0 0 j

theorem read_before {a b : MachineState} (ptr lim k : ℕ) (pre : ∀ i,i<lim→ b.memory i=a.memory i)
    (hi : ptr+2*k+2≤lim) :
    NLAPolynomialDegree.readComplex b.memory ptr k=NLAPolynomialDegree.readComplex a.memory ptr k:=by
  unfold NLAPolynomialDegree.readComplex
  congr 1 <;> apply pre <;> omega

theorem gathered_inputs {q R n : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (D : SourceData n 1 1)
    (roots vec st norm f : MachineState) (word : SourceWords n roots D)
    (span : NLARootLiteralInitialRoots.Spans n roots)
    (raw : NLALocalIterationCandidateData.Result sch n 1 1 (roots.indices 15) (roots.indices 17) (roots.indices 16)
      (roots.indices 17) (roots.indices 96081) (roots.indices 19) (roots.indices 20) (roots.indices 31)
      {NLARootInitialCandidateMarshal.published {roots with pc:=0} with pc:=0} vec)
    (stats : NLALocalIterationCandidateStatisticsData.Result {vec with pc:=0} st)
    (ready : Normalize.Ready {st with pc:=0} norm)
    (front : NLAIndividualReferenceSelectorFrontRoot.Result {norm with pc:=0} f)
    (saved : ∀ i,i<st.indices 31→ f.memory i=st.memory i) :
    ContiguousRows D (rootQuery n roots) f := by
  obtain ⟨wx,wy⟩:=NLARootInitialCandidateWords.result_words sch {roots with pc:=0} vec D word span raw
  have ptr (k : ℕ) (h1 : k=113612 ∨ k=113611) : f.indices k=st.indices k:=by
    rcases h1 with rfl|rfl <;>
      exact (front.cache.metadata _ (by unfold NLAIndividualReferenceSelectorFrontData.PublicIndex;decide)).trans
        (ready.indices _ (by decide) (by decide) (by decide))
  have X := stats.transpose_pointer
  have L := stats.Y_pointer
  have limit := stats.frontier
  change st.indices 113612=NLALocalIterationCandidateStatisticsData.transposeBase (vec.indices 0) (vec.indices 31) at X
  change st.indices 113611=vec.indices 16 at L
  change st.indices 31=NLALocalIterationCandidateStatisticsData.finalEnd (vec.indices 0) (vec.indices 31) at limit
  have grow : st.indices 31≤f.indices 31:=by
    have fr:=front.frontier
    change f.indices 31=norm.indices 31+4*norm.indices 0 at fr
    have nr:=ready.frontier
    change norm.indices 31=st.indices 31+2*st.indices 0 at nr
    omega
  have transSpan : st.indices 113612+2*(n*n)≤st.indices 31:=by
    rw [X,limit,raw.dimension]
    unfold NLALocalIterationCandidateStatisticsData.finalEnd NLALocalIterationCandidateStatisticsData.pairingBase
      NLALocalIterationCandidateStatisticsData.betaBase NLALocalIterationCandidateStatisticsData.alphaBase
    omega
  have vc : vec.indices 16+2*(n*n)≤vec.indices 31:=by simpa only [Nat.mul_assoc] using raw.left_live
  have vr : vec.indices 31≤st.indices 31:=by
    rw [limit];unfold NLALocalIterationCandidateStatisticsData.finalEnd NLALocalIterationCandidateStatisticsData.pairingBase
      NLALocalIterationCandidateStatisticsData.betaBase NLALocalIterationCandidateStatisticsData.alphaBase
      NLALocalIterationCandidateStatisticsData.transposeBase;omega
  have rowEnd (i j : Fin n) : n*i.val+j.val+1≤n*n:=by
    have ih : i.val+1≤n:=i.isLt
    have jh:=j.isLt
    have h:=Nat.mul_le_mul_left n ih
    rw [Nat.mul_add,Nat.mul_one] at h
    omega
  rw [raw.dimension] at X limit
  refine ⟨(ptr 113612 (Or.inl rfl)) ▸ transSpan.trans grow,(ptr 113611 (Or.inr rfl)) ▸ L ▸ vc.trans (vr.trans grow),?_,?_⟩
  · intro i j
    rw [ptr _ (Or.inl rfl),read_before _ _ _ saved (by have:=rowEnd i j;omega)]
    let qi : Fin (vec.indices 0):=⟨i.val,raw.dimension.symm ▸ i.isLt⟩
    let qj : Fin (vec.indices 0):=⟨j.val,raw.dimension.symm ▸ j.isLt⟩
    have tx:=stats.transpose qi qj
    change NLAPolynomialDegree.readComplex st.memory (st.indices 113612) (vec.indices 0*i.val+j.val)=
      NLAPolynomialDegree.readComplex vec.memory (vec.indices 15) (vec.indices 0*j.val+i.val) at tx
    rw [raw.dimension] at tx
    rw [tx,Nat.mul_comm n j.val]
    exact wx j i
  · intro i j
    rw [ptr _ (Or.inr rfl),L,read_before _ _ _ saved (by have:=rowEnd i j;omega)]
    have flat : ∀ k,k<vec.indices 31→ st.memory k=vec.memory k:=fun k hk=>stats.memory k (Or.inl hk)
    rw [read_before _ _ _ flat (by have:=rowEnd i j;omega),Nat.mul_comm n i.val]
    exact wy i j

end NLARootBatch
end
