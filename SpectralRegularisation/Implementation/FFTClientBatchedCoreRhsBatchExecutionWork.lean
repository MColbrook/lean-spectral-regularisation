module

/- Attributed source port of BatchedCoreRhsBatchExecutionWork; original pinned source SHA256 f5e19e838aec5355564ceaa1224eb3d8a8cf35c0a56fb3872132b6b32438b4bf. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreRhsBatchCallsWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreRhsBatchAlgebraWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreRhsBatchExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreTwoProductGeometry
open NLAFFTClientBatchedCoreTwoProductExecution NLAFFTClientBatchedCoreTwoProductWindowCall
open NLAFFTClientBatchedCoreRhsBatchData NLAFFTClientBatchedCoreRhsBatchProgram NLAFFTClientBatchedCoreRhsBatchCode
open NLAFFTClientBatchedCoreRhsBatchCache NLAFFTClientBatchedCoreRhsBatchPreparation NLAFFTClientBatchedCoreRhsBatchAlgebra
variable {q R : ℕ}

structure Valid (L : Layout) (start : ℕ) : Prop where
  order_pos : 0<L.order
  channels_pos : 0<L.channels
  channels_le : L.channels ≤ L.order
  beta_pos : 0<L.beta
  alpha_lower : 2*L.channels+1 ≤ L.alpha
  precision_pos : 0<L.halfPrecision
  start_lt : start<L.beta
  buffers_before : bufferEnd L ≤ L.output
  accumulator_before_arena : L.output+2*(L.beta*L.outputCount) ≤ L.arena
  matrix_arena : MatrixArena (productLayout L (batchCount L start))

def batchClock (K q R : ℕ) (L : Layout) (start : ℕ) : ℕ :=
  windowClock (gatherLayout L start (batchCount L start))+
    NLAFFTClientPolynomialTallSkinnyExecution.gridClock K q R (productLayout L (batchCount L start))+
    NLABatchedPolynomialJoinExecution.joinClock
      (NLAFFTClientBatchedCoreRhsBatchData.joinLayout L start (batchCount L start))+62

def MemoryFrame (K q R : ℕ) (L : Layout) (start : ℕ) (initial memory : ℕ → ℝ) : Prop :=
  ∀ z, (z<tileBase L ∨ bufferEnd L ≤ z) →
    (z<(NLAFFTClientBatchedCoreRhsBatchData.joinLayout L start (batchCount L start)).output ∨
      NLABatchedPolynomialJoinData.outputEnd
        (NLAFFTClientBatchedCoreRhsBatchData.joinLayout L start (batchCount L start)) ≤ z) →
    (z<L.arena ∨ NLAFFTClientPolynomialTallSkinnyInnerLoop.arenaEnd K q R (productLayout L (batchCount L start)) ≤ z) →
      memory z=initial z

def Updated (L : Layout) (start : ℕ) (initial memory : ℕ → ℝ) : Prop :=
  ∀ col<batchCount L start,∀ k<L.outputCount,
    NLAFFTClientBatchedPolynomialJoinGeometry.outputValue
      (NLAFFTClientBatchedCoreRhsBatchData.joinLayout L start (batchCount L start)) memory col k=
    NLAFFTClientBatchedPolynomialJoinGeometry.outputValue
      (NLAFFTClientBatchedCoreRhsBatchData.joinLayout L start (batchCount L start)) initial col k+
        (batchContribution L start (batchCount L start) initial col).coeff k

theorem advance_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (start : ℕ) (s : MachineState) (hpc : s.pc=address K scheme 11)
    (h : BatchReady L start s) :
    ∃ t, execute (rhsBatchProgram K scheme) 2 s=some t ∧ Halted (rhsBatchProgram K scheme) t ∧
      t.pc=address K scheme 12 ∧ Cached L t ∧ t.indices 22000=start+batchCount L start ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 22100 ≤ i → t.indices i=s.indices i) := by
  obtain ⟨t,he,ht,hc,hm,hr,hi,hh⟩:=NLAFFTClientBatchedCoreRhsBatchPreparation.assignments_execute
    K scheme L advanceAssignments 11 12 (by decide) rfl
      (by simp [advanceAssignments,destination]) (by simp [advanceAssignments,destination]) s hpc h.cached
  refine ⟨t,he,program_halted K scheme t ht,ht,hc,?_,hm,hr,hh⟩
  simp [hi,advanceAssignments,run,applyAssignment,destination,value,h.start_eq,h.count_eq]

theorem rhsBatchProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (start : ℕ) (s : MachineState)
    (hpc : s.pc=0) (hc : Cached L s) (hStart : s.indices 22000=start) (v : Valid L start) :
    ∃ ticks t, execute (rhsBatchProgram K scheme) ticks s=some t ∧ Halted (rhsBatchProgram K scheme) t ∧
      t.pc=address K scheme 12 ∧ Cached L t ∧ t.indices 22000=start+batchCount L start ∧
      ticks ≤ batchClock K q R L start ∧ Updated L start s.memory t.memory ∧
      (∀ z, z<tileBase L → t.memory z=s.memory z) ∧ MemoryFrame K q R L start s.memory t.memory ∧
      (∀ i, 22100 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  have hb : batchCount L start ≤ L.beta := (count_bounds L start).2.trans (Nat.sub_le _ _)
  have hbOrder : batchCount L start ≤ L.order := (count_bounds L start).1.trans v.channels_le
  have hsources:=product_sources_before L (batchCount L start) v.channels_pos v.beta_pos v.alpha_lower hb
  have hTile:=tile_before_second L (batchCount L start) v.channels_pos v.beta_pos v.alpha_lower hb
  have hTile0 : tileBase L ≤ tileEnd L (batchCount L start) := by simp only [tileEnd];omega
  have hSecondArena : secondBase L ≤ L.arena := by
    have h:=v.matrix_arena.output
    change secondBase L+_ ≤ L.arena at h
    omega
  have hTileSecond:=hTile0.trans hTile
  have hTileArena:=hTileSecond.trans hSecondArena
  have hSecondBuffer : secondBase L ≤ bufferEnd L := (buffer_order L).2.2.2.2.2
  have hTileBuffer:=hTileSecond.trans hSecondBuffer
  have hProdEnd:=product_end L (batchCount L start) hb
  obtain ⟨a,ea,pa,ha,ma,ra,ia⟩:=preparation_execute K scheme L start s hpc hc hStart
  obtain ⟨tg,b,eg,pg,hb',cg,ug,mg,ig,rg⟩:=NLAFFTClientBatchedCoreRhsBatchCalls.window_call K scheme L start
    (gatherLayout L start (batchCount L start)) gatherAssignments 5 6 7 (by decide) (by decide)
    rfl rfl (by simp [gatherAssignments,destination]) (gather_inputs L start)
    (gather_before L start (batchCount L start)) (by simp [gatherLayout]) a pa ha
  obtain ⟨tm,c,em,pm,hc',cm,um,mm,im,rm⟩:=NLAFFTClientBatchedCoreRhsBatchCalls.multiply_call K scheme hK hq L start
    (productLayout L (batchCount L start)) productAssignments 7 8 9 (by decide) (by decide)
    rfl rfl (by simp [productAssignments,destination]) (product_inputs L start) v.order_pos hbOrder
    (by simp [productLayout,twicePrecision,triplePrecision];omega)
    v.matrix_arena.left v.matrix_arena.right v.matrix_arena.output hsources.1 hsources.2 b pg hb'
  obtain ⟨tj,d,ej,pj,hd,cj,uj,mj,ij,rj⟩:=NLAFFTClientBatchedCoreRhsBatchCalls.join_call K scheme L start c pm hc' v.buffers_before
  obtain ⟨t,et,hh,pt,ht,hs,mt,rt,it⟩:=advance_execute K scheme L start d pj hd
  have he : execute (rhsBatchProgram K scheme) (22+tg+tm+tj+2) s=some t := by
    rw [execute_add,execute_add,execute_add,execute_add,ea,Option.bind_some,eg,Option.bind_some,
      em,Option.bind_some,ej,Option.bind_some]
    exact et
  have hGather : NLABatchedPolynomialWindowData.Completed (gatherLayout L start (batchCount L start))
      b.memory s.memory ((gatherLayout L start (batchCount L start)).outRows*
        (gatherLayout L start (batchCount L start)).outCols) := by simpa only [ma] using ug
  have hGatherPrefix : ∀ z, z<tileBase L → b.memory z=s.memory z := by
    intro z hz
    exact (mg z (Or.inl hz)).trans (congrFun ma z)
  have hStored : ∀ row<chunks L,∀ col<batchCount L start,
      NLAFFTClientPolynomialCoefficientArrayView.rowPolynomial c.memory (secondBase L) (triplePrecision L)
        (row*batchCount L start+col)=
        NLAFFTClientBatchedPolynomialProductRowModel.prefixPolynomial (triplePrecision L)
          (batchProduct L start (batchCount L start) s.memory row col) :=
    fun row hr col hcol =>
      second_stored L start (batchCount L start) s.memory b.memory c.memory hGather hGatherPrefix um row col hr hcol
  have hCOut : ∀ z, L.output ≤ z → z<L.output+2*(L.beta*L.outputCount) → c.memory z=s.memory z := by
    intro z hz hl
    have hTileEnd : (gatherLayout L start (batchCount L start)).output+
        2*(gatherLayout L start (batchCount L start)).outCount*
          ((gatherLayout L start (batchCount L start)).outRows*
            (gatherLayout L start (batchCount L start)).outCols) ≤ z := by
      rw [gather_end]
      exact hTile.trans (hSecondBuffer.trans (v.buffers_before.trans hz))
    exact (mm z (Or.inr (hProdEnd.trans (v.buffers_before.trans hz)))
      (Or.inl (lt_of_lt_of_le hl v.accumulator_before_arena))).trans
        ((mg z (Or.inr hTileEnd)).trans (congrFun ma z))
  have hOutEnd:=join_output_cropped L start (batchCount L start)
    (count_cropped L start (Nat.le_of_lt v.start_lt))
  have hUpdated : Updated L start s.memory t.memory := by
    intro col hcol k hk
    have hu:=uj col hcol k hk
    rw [joined_model L start (batchCount L start) s.memory c.memory hStored col hcol] at hu
    rw [mt]
    rw [hu]
    congr 1
    apply Complex.ext
    · apply hCOut
      · dsimp only [NLAFFTClientBatchedCoreRhsBatchData.joinLayout]
        omega
      · have h:=Nat.mul_le_mul_right L.outputCount (show col+1 ≤ batchCount L start by omega)
        have h2:=Nat.mul_le_mul_right L.outputCount
          (count_cropped L start (Nat.le_of_lt v.start_lt))
        dsimp only [NLAFFTClientBatchedCoreRhsBatchData.joinLayout]
        nlinarith only [h,h2,hk]
    · apply hCOut
      · dsimp only [NLAFFTClientBatchedCoreRhsBatchData.joinLayout]
        omega
      · have h:=Nat.mul_le_mul_right L.outputCount (show col+1 ≤ batchCount L start by omega)
        have h2:=Nat.mul_le_mul_right L.outputCount
          (count_cropped L start (Nat.le_of_lt v.start_lt))
        dsimp only [NLAFFTClientBatchedCoreRhsBatchData.joinLayout]
        nlinarith only [h,h2,hk]
  refine ⟨_,t,he,hh,pt,ht,hs,?_,hUpdated,?_,?_,?_,?_⟩
  · simp only [gatherAssignments,productAssignments,List.length_cons,List.length_nil] at cg cm
    dsimp only [batchClock]
    omega
  · intro z hz
    have hBelowSecond : z<secondBase L := lt_of_lt_of_le hz hTileSecond
    have hBelowArena : z<L.arena := lt_of_lt_of_le hz hTileArena
    have hBelowOut : z<(NLAFFTClientBatchedCoreRhsBatchData.joinLayout L start (batchCount L start)).output := by
      change z<L.output+2*(start*L.outputCount)
      exact lt_of_lt_of_le hz (hTileBuffer.trans (v.buffers_before.trans (Nat.le_add_right _ _)))
    exact (congrFun mt z).trans ((mj z (Or.inl hBelowOut)).trans
      ((mm z (Or.inl hBelowSecond) (Or.inl hBelowArena)).trans (hGatherPrefix z hz)))
  · intro z hzB hzO hzA
    have hg : z<(gatherLayout L start (batchCount L start)).output ∨
        (gatherLayout L start (batchCount L start)).output+
          2*(gatherLayout L start (batchCount L start)).outCount*
            ((gatherLayout L start (batchCount L start)).outRows*
              (gatherLayout L start (batchCount L start)).outCols) ≤ z := by
      rcases hzB with hz|hz
      · exact Or.inl hz
      · right
        rw [gather_end]
        exact hTile.trans (hSecondBuffer.trans hz)
    have hm' : z<(productLayout L (batchCount L start)).output ∨
        NLAFFTClientPolynomialTallSkinnyData.outputEnd (productLayout L (batchCount L start)) ≤ z := by
      rcases hzB with hz|hz
      · exact Or.inl (lt_of_lt_of_le hz hTileSecond)
      · exact Or.inr (hProdEnd.trans hz)
    exact (congrFun mt z).trans ((mj z hzO).trans ((mm z hm' hzA).trans
      ((mg z hg).trans (congrFun ma z))))
  · intro i hi
    exact (it i hi).trans ((ij i hi).trans ((im i hi).trans ((ig i hi).trans (ia i hi))))
  · intro i hi
    exact (congrFun rt i).trans ((rj i hi).trans ((rm i hi).trans ((rg i hi).trans (congrFun ra i))))

end NLAFFTClientBatchedCoreRhsBatchExecution
