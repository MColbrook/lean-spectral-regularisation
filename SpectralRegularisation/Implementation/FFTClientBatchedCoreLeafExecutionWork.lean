module

/- Attributed source port of BatchedCoreLeafExecutionWork; original pinned source SHA256 07df41212533cb93c82a96ddc34e42d637c329acedb79115cf7f70a08cfd818a. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreLeafAlgebraWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreGathersTailWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductFrameWork

@[expose] public section

/-! Semantic refinement of the unchanged Core65 leaf branch. The first
product is truncated before U is applied, and the old accumulator is protected
by an explicit ordinary address separation from shared matrix scratch. -/
noncomputable section
namespace NLAFFTClientBatchedCoreLeafExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductProgram NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreTwoProductBuffers
open NLAFFTClientBatchedCoreTwoProductArguments NLAFFTClientBatchedCoreTwoProductGeometry NLAFFTClientBatchedCoreTwoProductExecution
open NLAFFTClientBatchedCoreTwoProductWindowCall NLAFFTClientBatchedCoreTwoProductMultiplyCall NLAFFTClientBatchedCoreTwoProductJoinCall
open NLABatchedCoreTwoProductWindowReference NLAFFTClientBatchedCoreTwoProductWindowGeometry
open NLAFFTClientBatchedCoreLeafModel NLAFFTClientBatchedCoreLeafAlgebra
variable {q R : ℕ}

def Updated (L : Layout) (initial memory : ℕ → ℝ) : Prop :=
  ∀ col<L.beta,∀ k<L.outputCount,NLAFFTClientBatchedPolynomialJoinGeometry.outputValue (joinLayout L) memory col k=
    NLAFFTClientBatchedPolynomialJoinGeometry.outputValue (joinLayout L) initial col k+(canonicalLeaf L initial col).coeff k

theorem leafProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (hMode : L.mode≠0) (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s) (v : Valid L)
    (hOutArena : L.output+2*(L.beta*L.outputCount) ≤ L.arena) :
    ∃ ticks t,execute (twoProductProgram K scheme) ticks s=some t ∧ Halted (twoProductProgram K scheme) t ∧
      t.pc=address K scheme 20 ∧ Ready L t ∧ ticks ≤ executionClock K q R L ∧ t.indices 17=bufferEnd L ∧
      Updated L s.memory t.memory ∧ (∀ z,z<L.buffer → t.memory z=s.memory z) ∧
      NLAFFTClientBatchedCoreTwoProductFrame.MemoryFrame K q R L s.memory t.memory ∧
      (∀ i,18200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  have bo:=buffer_order L
  have hB1 : L.buffer ≤ firstBase L :=bo.1.trans (bo.2.1.trans (bo.2.2.1.trans bo.2.2.2.1))
  have h12 : firstBase L ≤ secondBase L :=bo.2.2.2.2.1
  have h2End : secondBase L ≤ bufferEnd L :=bo.2.2.2.2.2
  have hBOut : L.buffer ≤ L.output :=hB1.trans (h12.trans (h2End.trans v.buffers_before))
  have h1Arena : firstBase L ≤ L.arena := by
    have h:=v.first_arena.output
    change firstBase L+_ ≤ L.arena at h
    omega
  have h2Arena : secondBase L ≤ L.arena := by
    have h:=v.second_arena.output
    change secondBase L+_ ≤ L.arena at h
    omega
  have hBAr : L.buffer ≤ L.arena :=hB1.trans h1Arena
  obtain ⟨a,ea,pa,ra,ma,xa,ia⟩:=NLAFFTClientBatchedCoreTwoProductPrelude.prelude_execute K scheme L s hpc hi v.precision_pos
  obtain ⟨tg,b,eg,pg,rg,cg,ugw,ugv,ugr,mg,ig,xg,mgTail⟩:=
    NLAFFTClientBatchedCoreGathersTail.gathers_execute_tail K scheme L a pa ra v.weights_read v.left_read v.right_read
  obtain ⟨t1,c,e1,p1,r1,c1,u1,m1,i1,x1⟩:=multiply_call K scheme hK hq L (firstLayout L)
    firstAssignments 13 14 15 (by decide) (by decide) rfl rfl
    (by simp [firstAssignments,destination]) (first_ready L) v.order_pos
    (column_bounds L v.channels_le v.beta_le).1 (truncation_bounds L).1
    v.first_arena.left v.first_arena.right v.first_arena.output
    (first_sources_before L).1 (first_sources_before L).2 b pg rg
  obtain ⟨t2,d,e2,p2,r2,c2,u2,m2,i2,x2⟩:=multiply_call K scheme hK hq L (secondLayout L)
    secondAssignments 15 16 17 (by decide) (by decide) rfl rfl
    (by simp [secondAssignments,destination]) (second_ready L) v.order_pos
    (column_bounds L v.channels_le v.beta_le).2 (truncation_bounds L).2
    v.second_arena.left v.second_arena.right v.second_arena.output
    (second_sources_before L).1 (second_sources_before L).2 c p1 r1
  obtain ⟨tj,e,ej,pj,rj,cj,uj,mj,ij,xj⟩:=join_call K scheme L d p2 r2 v.buffers_before
  obtain ⟨t,et,ht,pt,rt,out,mt,xt,it⟩:=return_execute K scheme L e pj rj
  have he : execute (twoProductProgram K scheme) (3*chunks L+74+tg+t1+t2+tj+2) s=some t := by
    rw [execute_add,execute_add,execute_add,execute_add,execute_add,ea,Option.bind_some,eg,Option.bind_some,
      e1,Option.bind_some,e2,Option.bind_some,ej,Option.bind_some]
    exact et
  have uw0 : NLABatchedPolynomialWindowData.Completed (weightLayout L) b.memory s.memory
      ((weightLayout L).outRows*(weightLayout L).outCols) := by simpa only [ma] using ugw
  have uv0 : NLABatchedPolynomialWindowData.Completed (leftLayout L) b.memory s.memory
      ((leftLayout L).outRows*(leftLayout L).outCols) := by simpa only [ma] using ugv
  have ur0 : NLABatchedPolynomialWindowData.Completed (rightLayout L) b.memory s.memory
      ((rightLayout L).outRows*(rightLayout L).outCols) := by simpa only [ma] using ugr
  have uw1 : NLABatchedPolynomialWindowData.Completed (weightLayout L) c.memory s.memory
      ((weightLayout L).outRows*(weightLayout L).outCols) := by
    apply completed_output_frame _ _ _ b.memory c.memory uw0
    intro z _ hz
    rw [weight_end L] at hz
    have hz1 : z<firstBase L :=lt_of_lt_of_le hz (bo.2.2.1.trans bo.2.2.2.1)
    exact m1 z (Or.inl hz1) (Or.inl (lt_of_lt_of_le hz1 h1Arena))
  have hFirst : ∀ a<L.alpha,∀ col<L.beta,
      NLAFFTClientPolynomialCoefficientArrayView.rowPolynomial c.memory (firstBase L) L.halfPrecision (a*L.beta+col)=
        NLAFFTClientBatchedPolynomialProductRowModel.prefixPolynomial L.halfPrecision
          (NLAFFTClientBatchedCoreFirstProductModel.firstProduct L s.memory a col) := by
    intro a ha col hc
    exact first_stored_leaf L s.memory b.memory c.memory hMode uw0 uv0 ur0 u1 a col ha hc
  have hStored : ∀ row<chunks L,∀ col<L.beta,
      NLAFFTClientPolynomialCoefficientArrayView.rowPolynomial d.memory (secondBase L) (twicePrecision L) (row*L.beta+col)=
        leafProduct L s.memory row col := by
    intro row hr col hc
    exact second_stored_leaf L s.memory c.memory d.memory hMode uw1 hFirst u2 row col hr hc
  have hOutD : ∀ z,L.output ≤ z → z<L.output+2*(L.beta*L.outputCount) → d.memory z=s.memory z := by
    intro z hz hl
    have hzA : z<L.arena :=lt_of_lt_of_le hl hOutArena
    have hEnd1 : NLAFFTClientPolynomialTallSkinnyData.outputEnd (firstLayout L) ≤ z := by
      have h:=(output_capacities L).1
      change (firstLayout L).output+2*((firstLayout L).rows*(firstLayout L).cols*(firstLayout L).keep) ≤ _ at h
      have h' : NLAFFTClientPolynomialTallSkinnyData.outputEnd (firstLayout L) ≤ secondBase L := by
        simpa only [NLAFFTClientPolynomialTallSkinnyData.outputEnd,NLAFFTClientPolynomialTallSkinnyData.outputWords,
          NLAFFTClientPolynomialTallSkinnyData.outputCount,NLAFFTClientPolynomialTallSkinnyData.outputStride,Nat.mul_assoc] using h
      exact h'.trans (h2End.trans (v.buffers_before.trans hz))
    have hEnd2 : NLAFFTClientPolynomialTallSkinnyData.outputEnd (secondLayout L) ≤ z := by
      have h:=(output_capacities L).2
      have h' : NLAFFTClientPolynomialTallSkinnyData.outputEnd (secondLayout L) ≤ bufferEnd L := by
        simpa only [NLAFFTClientPolynomialTallSkinnyData.outputEnd,NLAFFTClientPolynomialTallSkinnyData.outputWords,
          NLAFFTClientPolynomialTallSkinnyData.outputCount,NLAFFTClientPolynomialTallSkinnyData.outputStride,Nat.mul_assoc] using h
      exact h'.trans (v.buffers_before.trans hz)
    exact (m2 z (Or.inr hEnd2) (Or.inl hzA)).trans ((m1 z (Or.inr hEnd1) (Or.inl hzA)).trans
      ((mgTail z (h12.trans (h2End.trans (v.buffers_before.trans hz)))).trans (congrFun ma z)))
  have hUpdated : Updated L s.memory t.memory := by
    intro col hc k hk
    have hu:=uj col hc k hk
    rw [joined_leaf_model L s.memory d.memory hMode hStored col hc,
      leafContribution_eq_canonicalLeaf L s.memory v.precision_pos col] at hu
    have hOld : NLAFFTClientBatchedPolynomialJoinGeometry.outputValue (joinLayout L) d.memory col k=
        NLAFFTClientBatchedPolynomialJoinGeometry.outputValue (joinLayout L) s.memory col k := by
      apply Complex.ext
      · apply hOutD
        · change L.output ≤ L.output+2*(col*L.outputCount+k)
          omega
        · have hm:=Nat.mul_le_mul_right L.outputCount (show col+1 ≤ L.beta by omega)
          change L.output+2*(col*L.outputCount+k)<L.output+2*(L.beta*L.outputCount)
          nlinarith only [hm,hk]
      · apply hOutD
        · change L.output ≤ L.output+2*(col*L.outputCount+k)+1
          omega
        · have hm:=Nat.mul_le_mul_right L.outputCount (show col+1 ≤ L.beta by omega)
          change L.output+2*(col*L.outputCount+k)+1<L.output+2*(L.beta*L.outputCount)
          nlinarith only [hm,hk]
    rw [mt]
    exact hu.trans (congrArg (fun z : ℂ => z+(canonicalLeaf L s.memory col).coeff k) hOld)
  refine ⟨_,t,he,ht,pt,rt,?_,out,hUpdated,?_,?_,?_,?_⟩
  · simp only [firstAssignments,secondAssignments,List.length_cons,List.length_nil] at c1 c2
    dsimp only [executionClock]
    omega
  · intro z hz
    exact (congrFun mt z).trans ((mj z (Or.inl (lt_of_lt_of_le hz hBOut))).trans
      ((m2 z (Or.inl (lt_of_lt_of_le hz (hB1.trans h12))) (Or.inl (lt_of_lt_of_le hz hBAr))).trans
        ((m1 z (Or.inl (lt_of_lt_of_le hz hB1)) (Or.inl (lt_of_lt_of_le hz hBAr))).trans
          ((mg z hz).trans (congrFun ma z)))))
  · intro z hzB hzO hzA
    have hzA1 : z<L.arena ∨ NLAFFTClientPolynomialTallSkinnyInnerLoop.arenaEnd K q R (firstLayout L) ≤ z := by
      rcases hzA with hz|hz
      · exact Or.inl hz
      · exact Or.inr ((le_max_left _ _).trans hz)
    have hzA2 : z<L.arena ∨ NLAFFTClientPolynomialTallSkinnyInnerLoop.arenaEnd K q R (secondLayout L) ≤ z := by
      rcases hzA with hz|hz
      · exact Or.inl hz
      · exact Or.inr ((le_max_right _ _).trans hz)
    have hm1 : z<(firstLayout L).output ∨ NLAFFTClientPolynomialTallSkinnyData.outputEnd (firstLayout L) ≤ z := by
      rcases hzB with hz|hz
      · exact Or.inl (lt_of_lt_of_le hz hB1)
      · right
        have h:=(output_capacities L).1
        dsimp only [NLAFFTClientPolynomialTallSkinnyData.outputEnd,NLAFFTClientPolynomialTallSkinnyData.outputWords,
          NLAFFTClientPolynomialTallSkinnyData.outputCount,NLAFFTClientPolynomialTallSkinnyData.outputStride]
        nlinarith only [h,h2End,hz]
    have hm2 : z<(secondLayout L).output ∨ NLAFFTClientPolynomialTallSkinnyData.outputEnd (secondLayout L) ≤ z := by
      rcases hzB with hz|hz
      · exact Or.inl (lt_of_lt_of_le hz (hB1.trans h12))
      · right
        have h:=(output_capacities L).2
        dsimp only [NLAFFTClientPolynomialTallSkinnyData.outputEnd,NLAFFTClientPolynomialTallSkinnyData.outputWords,
          NLAFFTClientPolynomialTallSkinnyData.outputCount,NLAFFTClientPolynomialTallSkinnyData.outputStride]
        nlinarith only [h,hz]
    have hmg : b.memory z=s.memory z := by
      rcases hzB with hz|hz
      · exact (mg z hz).trans (congrFun ma z)
      · exact (mgTail z (h12.trans (h2End.trans hz))).trans (congrFun ma z)
    exact (congrFun mt z).trans ((mj z hzO).trans ((m2 z hm2 hzA2).trans ((m1 z hm1 hzA1).trans hmg)))
  · intro i his
    exact (it i his).trans ((ij i his).trans ((i2 i his).trans ((i1 i his).trans ((ig i his).trans (ia i his)))))
  · intro i his
    exact (congrFun xt i).trans ((xj i his).trans ((x2 i his).trans ((x1 i his).trans ((xg i his).trans (congrFun xa i)))))

end NLAFFTClientBatchedCoreLeafExecution
