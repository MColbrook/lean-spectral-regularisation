module

/- Attributed source port of BatchedCoreSharedLowerExecutionWork; original pinned source SHA256 9fcdf4dc4517b9fd55bf861b846141bd962ad12e8bd3c711dd170c8b3932aa64. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreSharedLowerCodeWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreRhsBatchOriginalModelWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreSharedLowerExecution
open DeterministicSpectralRegularisation
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreTwoProductBuffers NLAFFTClientBatchedCoreTwoProductGeometry
open NLAFFTClientBatchedCoreRhsBatchData NLAFFTClientBatchedCoreRhsBatchCache NLAFFTClientBatchedCoreRhsBatchLoopData
open NLAFFTClientBatchedCoreFirstProductModel NLAFFTClientBatchedCoreRhsBatchOriginalModel
open NLAFFTClientBatchedCoreSharedLowerProgram NLAFFTClientBatchedCoreSharedLowerCode
open NLAFFTClientPolynomialCoefficientArrayView
variable {q R : ℕ}

structure Valid (L : Layout) : Prop where
  first : NLAFFTClientBatchedCoreFirstKernelPrefix.FirstValid L
  loop : NLAFFTClientBatchedCoreRhsBatchLoopData.Valid L

def sharedClock (K q R : ℕ) (L : Layout) : ℕ :=
  NLAFFTClientBatchedCoreFirstKernelPrefix.prefixClock K q R L+batches L*roundBudget K q R L+5

def scratchEnd (K q R : ℕ) (L : Layout) : ℕ :=
  max (NLAFFTClientPolynomialTallSkinnyInnerLoop.arenaEnd K q R (firstLayout L))
    (NLAFFTClientPolynomialTallSkinnyInnerLoop.arenaEnd K q R (productLayout L L.channels))

def MemoryFrame (K q R : ℕ) (L : Layout) (initial memory : ℕ → ℝ) : Prop :=
  ∀ z,(z<L.buffer ∨ bufferEnd L ≤ z) →
    (z<L.output ∨ L.output+2*(L.beta*L.outputCount) ≤ z) →
    (z<L.arena ∨ scratchEnd K q R L ≤ z) → memory z=initial z

def Updated (L : Layout) (initial memory : ℕ → ℝ) : Prop :=
  ∀ col<L.beta,∀ k<L.outputCount,
    NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L memory col k=
      NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L initial col k+
        (originalContribution L initial col).coeff k

theorem sharedLowerProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (hMode : L.mode=0)
    (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s) (v : Valid L) :
    ∃ ticks t, execute (sharedLowerProgram K scheme) ticks s=some t ∧ Halted (sharedLowerProgram K scheme) t ∧
      t.pc=address K scheme 2 ∧ Cached L t ∧ t.indices 22000=L.beta ∧ ticks ≤ sharedClock K q R L ∧
      Updated L s.memory t.memory ∧
      (∀ row<chunks L,∀ col<L.channels,
        rowPolynomial t.memory (firstBase L) (twicePrecision L) (row*L.channels+col)=
          firstProduct L s.memory row col) ∧
      NLABatchedPolynomialWindowData.Completed (rightLayout L) t.memory s.memory
        ((rightLayout L).outRows*(rightLayout L).outCols) ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧ MemoryFrame K q R L s.memory t.memory ∧
      (∀ i,22100 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  have hi0 : Inputs L initial :=
    ⟨hi.order_eq,hi.alpha_eq,hi.beta_eq,hi.channels_eq,hi.precision_eq,hi.weightCount_eq,
      hi.outputCount_eq,hi.shift_eq,hi.mode_eq,hi.weights_eq,hi.left_eq,hi.right_eq,
      hi.output_eq,hi.buffer_eq,hi.arena_eq⟩
  obtain ⟨tf,u,ef,hf,pf,cu,cf,hFirst,hRight,hLow,iu,ru,fu⟩:=
    NLAFFTClientBatchedCoreFirstKernelPrefix.firstKernelProgram_correct K scheme hK hq L hMode initial rfl hi0 v.first
  have hp0 : s.pc=address K scheme 0 := by simpa [address] using hpc
  have hCallFirst:=execute_call K scheme 0 1 (NLAFFTClientBatchedCoreFirstKernelCode.firstKernelProgram K scheme)
    (by decide) rfl s u hp0 tf ef hf
  let a:=callResult K scheme 0 1 u
  have ca : Cached L {a with pc:=0} := cached_transfer L u _ ⟨cu.1,cu.2.1⟩ (fun _ _ _ => rfl)
  obtain ⟨tl,b,el,hl,pl,cb,sb,cl,ub,mb,fb,ib,rb⟩:=
    NLAFFTClientBatchedCoreRhsBatchLoopExecution.rhsLoopProgram_correct K scheme hK hq L v.loop {a with pc:=0} rfl ca
  have hCallLoop:=execute_call K scheme 1 2 (NLAFFTClientBatchedCoreRhsBatchLoopProgram.rhsLoopProgram K scheme)
    (by decide) rfl a b rfl tl el hl
  let t:=callResult K scheme 1 2 b
  have he : execute (sharedLowerProgram K scheme) (tf+1+(tl+1)) s=some t := by
    rw [execute_add,hCallFirst,Option.bind_some]
    exact hCallLoop
  have hBaseTile : firstBase L ≤ tileBase L := by simp only [tileBase];omega
  have hBufferTile : L.buffer ≤ tileBase L :=
    ((buffer_order L).1.trans ((buffer_order L).2.1.trans
      ((buffer_order L).2.2.1.trans (buffer_order L).2.2.2.1))).trans hBaseTile
  have hOldOutput : ∀ z,L.output ≤ z → z<L.output+2*(L.beta*L.outputCount) → a.memory z=s.memory z := by
    intro z hz hl'
    exact fu z (Or.inr (v.loop.buffers_before.trans hz))
      (Or.inl (lt_of_lt_of_le hl' v.loop.accumulator_before_arena))
  have hFirstA : ∀ row<chunks L,∀ col<L.channels,
      rowPolynomial a.memory (firstBase L) (twicePrecision L) (row*L.channels+col)=firstProduct L s.memory row col := hFirst
  have hRightA : NLABatchedPolynomialWindowData.Completed (rightLayout L) a.memory s.memory
      ((rightLayout L).outRows*(rightLayout L).outCols) := hRight
  have hUpdated : Updated L s.memory t.memory := by
    intro col hcol k hk
    have h:=ub col hcol k hk
    rw [contribution_from_first L s.memory a.memory hMode hFirstA hRightA col hcol] at h
    change NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L b.memory col k=
      NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L a.memory col k+(originalContribution L s.memory col).coeff k at h
    have hOld : NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L a.memory col k=
        NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L s.memory col k := by
      apply Complex.ext
      · apply hOldOutput
        · omega
        · have hm:=Nat.mul_le_mul_right L.outputCount (show col+1 ≤ L.beta by omega)
          nlinarith only [hm,hk]
      · apply hOldOutput
        · omega
        · have hm:=Nat.mul_le_mul_right L.outputCount (show col+1 ≤ L.beta by omega)
          nlinarith only [hm,hk]
    exact h.trans (congrArg (fun z : ℂ => z+(originalContribution L s.memory col).coeff k) hOld)
  have hFirstT : ∀ row<chunks L,∀ col<L.channels,
      rowPolynomial t.memory (firstBase L) (twicePrecision L) (row*L.channels+col)=firstProduct L s.memory row col := by
    intro row hr col hc
    have hm:=Nat.mul_le_mul_right L.channels (show row+1 ≤ chunks L by omega)
    have he : row*L.channels+col<chunks L*L.channels := by nlinarith only [hm,hc]
    have hSpan : firstBase L+2*((chunks L*L.channels)*twicePrecision L) ≤ tileBase L := by
      have h:=first_before_tile L
      dsimp only [firstEnd,twicePrecision] at *
      nlinarith only [h]
    exact (NLAFFTClientPolynomialArrayViewFrame.row_prefix a.memory b.memory (firstBase L)
      (chunks L*L.channels) (twicePrecision L) (row*L.channels+col) (tileBase L) mb hSpan he).trans
        (hFirstA row hr col hc)
  have hRightT : NLABatchedPolynomialWindowData.Completed (rightLayout L) t.memory s.memory
      ((rightLayout L).outRows*(rightLayout L).outCols) := by
    apply NLABatchedCoreTwoProductWindowReference.completed_output_frame _ _ _ a.memory b.memory hRightA
    intro z _ hz
    apply mb
    exact lt_of_lt_of_le hz ((NLAFFTClientBatchedCoreTwoProductWindowGeometry.right_end L).trans hBaseTile)
  refine ⟨_,t,he,program_halted K scheme t rfl,rfl,cached_transfer L b t cb (fun _ _ _ => rfl),sb,
    by dsimp only [sharedClock];omega,hUpdated,hFirstT,hRightT,?_,?_,?_,?_⟩
  · intro z hz
    exact (mb z (lt_of_lt_of_le hz hBufferTile)).trans (hLow z hz)
  · intro z hzB hzO hzA
    have hzT : z<tileBase L ∨ bufferEnd L ≤ z := hzB.imp
      (fun hz => lt_of_lt_of_le hz hBufferTile) id
    have hzA1 : z<L.arena ∨ NLAFFTClientPolynomialTallSkinnyInnerLoop.arenaEnd K q R (firstLayout L) ≤ z := by
      rcases hzA with hz|hz
      · exact Or.inl hz
      · exact Or.inr ((le_max_left _ _).trans hz)
    have hzA2 : z<L.arena ∨ NLAFFTClientPolynomialTallSkinnyInnerLoop.arenaEnd K q R (productLayout L L.channels) ≤ z := by
      rcases hzA with hz|hz
      · exact Or.inl hz
      · exact Or.inr ((le_max_right _ _).trans hz)
    exact (fb z hzT hzO hzA2).trans (fu z hzB hzA1)
  · intro i his
    exact (ib i his).trans (iu i (by omega))
  · intro i his
    exact (rb i his).trans (ru i his)

end NLAFFTClientBatchedCoreSharedLowerExecution
