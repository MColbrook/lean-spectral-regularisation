module

/- Attributed source port of BatchedCoreFirstKernelPrefixWork; original pinned source SHA256 c75d89d42dc5ae491ae88d1ba59c440e2fcd080dc34e29bc76069d2384f0cf54. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreFirstKernelPreludeWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreFirstKernelGathersWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreFirstKernelMultiplyCallWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreFirstProductModelWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductExecutionWork

@[expose] public section

/-! Closed callable lower first-product kernel for ALL RHS counts beta.
C1 and the full padded W table are derived from original words and retained
for the later charged RHS-block loop. -/
noncomputable section
namespace NLAFFTClientBatchedCoreFirstKernelPrefix
open NLAFFTClientBatchedCoreFirstKernelCode
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductProgram NLAFFTClientBatchedCoreTwoProductData
open NLAFFTClientBatchedCoreTwoProductBuffers NLAFFTClientBatchedCoreTwoProductArguments
open NLAFFTClientBatchedCoreTwoProductGeometry NLAFFTClientBatchedCoreFirstKernelGathers
open NLAFFTClientBatchedCoreFirstKernelMultiplyCall NLAFFTClientBatchedCoreFirstKernelWindowCall
open NLABatchedCoreTwoProductWindowReference NLAFFTClientBatchedCoreTwoProductExecution
open NLAFFTClientBatchedCoreFirstProductModel NLAFFTClientBatchedPolynomialProductRowModel
open NLAFFTClientPolynomialCoefficientArrayView
variable {q R : ℕ}

structure FirstValid (L : Layout) : Prop where
  order_pos : 0<L.order
  channels_le : L.channels ≤ L.order
  precision_pos : 0<L.halfPrecision
  weights_read : sourceReadEnd (weightLayout L) ≤ L.buffer
  left_read : sourceReadEnd (leftLayout L) ≤ L.buffer
  right_read : sourceReadEnd (rightLayout L) ≤ L.buffer
  first_arena : MatrixArena (firstLayout L)

def prefixClock (K q R : ℕ) (L : Layout) : ℕ :=
  3*chunks L+134+windowClock (weightLayout L)+windowClock (leftLayout L)+windowClock (rightLayout L)+
    NLAFFTClientPolynomialTallSkinnyExecution.gridClock K q R (firstLayout L)

def FirstMemoryFrame (K q R : ℕ) (L : Layout) (initial memory : ℕ → ℝ) : Prop :=
  ∀ z, (z<L.buffer ∨ bufferEnd L ≤ z) →
    (z<L.arena ∨ NLAFFTClientPolynomialTallSkinnyInnerLoop.arenaEnd K q R (firstLayout L) ≤ z) → memory z=initial z

theorem firstKernelProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (hMode : L.mode=0)
    (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s) (v : FirstValid L) :
    ∃ ticks t, execute (firstKernelProgram K scheme) ticks s=some t ∧ Halted (firstKernelProgram K scheme) t ∧
      t.pc=address K scheme 15 ∧ Ready L t ∧ ticks ≤ prefixClock K q R L ∧
      (∀ row<chunks L,∀ col<L.channels,
        rowPolynomial t.memory (firstBase L) (twicePrecision L) (row*L.channels+col)=
          firstProduct L s.memory row col) ∧
      NLABatchedPolynomialWindowData.Completed (rightLayout L) t.memory s.memory
        ((rightLayout L).outRows*(rightLayout L).outCols) ∧
      (∀ z, z<L.buffer → t.memory z=s.memory z) ∧
      (∀ i, 18200 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) ∧ FirstMemoryFrame K q R L s.memory t.memory := by
  obtain ⟨a,ea,pa,ra,ma,xa,ia⟩:=NLAFFTClientBatchedCoreFirstKernelPrelude.prelude_execute K scheme L s hpc hi v.precision_pos
  obtain ⟨tg,b,eg,pg,rg,cg,uw,uv,ur,mg,ig,xg,mgTail⟩:=gathers_execute K scheme L a pa ra v.weights_read v.left_read v.right_read
  have firstColsBound : (firstLayout L).cols ≤ L.order := by
    simpa [firstLayout,firstCols,hMode] using v.channels_le
  obtain ⟨tm,t,em,pm,rm,cm,um,mm,im,xm⟩:=multiply_call K scheme hK hq L (firstLayout L)
    firstAssignments 13 14 15 (by decide) (by decide) rfl rfl
    (by simp [firstAssignments,destination]) (first_ready L) v.order_pos firstColsBound (truncation_bounds L).1
    v.first_arena.left v.first_arena.right v.first_arena.output
    (first_sources_before L).1 (first_sources_before L).2 b pg rg
  have he : execute (firstKernelProgram K scheme) (3*chunks L+74+tg+tm) s=some t := by
    rw [execute_add,execute_add,ea,Option.bind_some,eg,Option.bind_some]
    exact em
  have hc : 3*chunks L+74+tg+tm ≤ prefixClock K q R L := by
    simp only [firstAssignments,List.length_cons,List.length_nil] at cm
    dsimp only [prefixClock]
    omega
  have uw0 : NLABatchedPolynomialWindowData.Completed (weightLayout L) b.memory s.memory
      ((weightLayout L).outRows*(weightLayout L).outCols) := by simpa only [ma] using uw
  have uv0 : NLABatchedPolynomialWindowData.Completed (leftLayout L) b.memory s.memory
      ((leftLayout L).outRows*(leftLayout L).outCols) := by simpa only [ma] using uv
  have ur0 : NLABatchedPolynomialWindowData.Completed (rightLayout L) b.memory s.memory
      ((rightLayout L).outRows*(rightLayout L).outCols) := by simpa only [ma] using ur
  have hbFirst : L.buffer ≤ firstBase L := by
    have bo:=buffer_order L
    exact bo.1.trans (bo.2.1.trans (bo.2.2.1.trans bo.2.2.2.1))
  have firstBeforeArena : firstBase L ≤ L.arena := by
    have ho:=v.first_arena.output
    change firstBase L+_ ≤ L.arena at ho
    omega
  have rightRetained : NLABatchedPolynomialWindowData.Completed (rightLayout L) t.memory s.memory
      ((rightLayout L).outRows*(rightLayout L).outCols) := by
    apply NLABatchedCoreTwoProductWindowReference.completed_output_frame _ _ _ b.memory t.memory ur0
    intro z _ hz
    have hzFirst : z<firstBase L := lt_of_lt_of_le hz (NLAFFTClientBatchedCoreTwoProductWindowGeometry.right_end L)
    exact mm z (Or.inl hzFirst) (Or.inl (lt_of_lt_of_le hzFirst firstBeforeArena))
  refine ⟨_,t,he,program_halted K scheme t pm,pm,rm,hc,?_,rightRetained,?_,?_,?_,?_⟩
  · intro row hr col hcol
    have hr' : row<(firstLayout L).rows := by simpa [firstLayout,firstRows,hMode] using hr
    have hc' : col<(firstLayout L).cols := by simpa [firstLayout,firstCols,hMode] using hcol
    have hs:=first_stored L s.memory b.memory t.memory uw0 uv0 ur0 um row col hr' hc'
    have hp : prefixPolynomial (firstKeep L) (firstProduct L s.memory row col)=firstProduct L s.memory row col := by
      apply prefix_eq_of_degree_lt
      simpa only [firstKeep,if_pos hMode] using first_degree L s.memory row col
    rw [hp] at hs
    simpa only [firstCols,firstKeep,if_pos hMode] using hs
  · intro z hz
    have bo:=buffer_order L
    have hb1 : L.buffer ≤ firstBase L := bo.1.trans (bo.2.1.trans (bo.2.2.1.trans bo.2.2.2.1))
    have hbArena : L.buffer ≤ L.arena := by
      have ho:=v.first_arena.output
      change firstBase L+_ ≤ L.arena at ho
      omega
    exact (mm z (Or.inl (lt_of_lt_of_le hz hb1)) (Or.inl (lt_of_lt_of_le hz hbArena))).trans
      ((mg z hz).trans (congrFun ma z))
  · intro i hi'
    exact (im i hi').trans ((ig i hi').trans (ia i hi'))
  · intro i hi'
    exact (xm i hi').trans ((xg i hi').trans (congrFun xa i))
  · intro z hzB hzA
    have e1 : NLAFFTClientPolynomialTallSkinnyData.outputEnd (firstLayout L) ≤ bufferEnd L := by
      have ho : NLAFFTClientPolynomialTallSkinnyData.outputEnd (firstLayout L) ≤ secondBase L := by
        simpa only [NLAFFTClientPolynomialTallSkinnyData.outputEnd,NLAFFTClientPolynomialTallSkinnyData.outputWords,
          NLAFFTClientPolynomialTallSkinnyData.outputCount,NLAFFTClientPolynomialTallSkinnyData.outputStride,Nat.mul_assoc]
          using (output_capacities L).1
      exact ho.trans (buffer_order L).2.2.2.2.2
    rcases hzB with hz|hz
    · exact (mm z (Or.inl (lt_of_lt_of_le hz hbFirst)) hzA).trans ((mg z hz).trans (congrFun ma z))
    · have hFirstEnd : firstBase L ≤ bufferEnd L :=
        (buffer_order L).2.2.2.2.1.trans (buffer_order L).2.2.2.2.2
      exact (mm z (Or.inr (e1.trans hz)) hzA).trans ((mgTail z (hFirstEnd.trans hz)).trans (congrFun ma z))

end NLAFFTClientBatchedCoreFirstKernelPrefix
