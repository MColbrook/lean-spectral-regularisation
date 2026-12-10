module

/- Attributed source port of BatchedCorePackedLeafExecutionWork; original pinned source SHA256 c76c6b7b31bef90216909b3abfd51d69d571acedfb636e9fcd68edd598ecae11. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCorePackedLeafDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCorePackedLeafExecution
open DeterministicSpectralRegularisation
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreLeafRepackData
open NLAFFTClientBatchedCoreLeafRepackCache NLAFFTClientBatchedCoreLeafRepackExecution NLAFFTClientBatchedCoreLeafRepackAlgebra
open NLAFFTClientBatchedCoreLeafBatchData NLAFFTClientBatchedCoreLeafBatchLoopData NLAFFTClientBatchedCoreLeafBatchLoopInvariant
open NLAFFTClientBatchedCorePackedLeafProgram NLAFFTClientBatchedCorePackedLeafCode NLAFFTClientBatchedCorePackedLeafData
variable {q R : ℕ}

def PackedUpdated (L : Layout) (initial memory : ℕ → ℝ) : Prop :=
  ∀ col : Fin L.beta,∀ k<L.outputCount,outputValue L memory col.val k=
    outputValue L initial col.val k+(sourcePackedLeaf L initial col).coeff k

theorem packedLeafProgram_correct (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 32 ≤ K) (hq : 2 ≤ q) (L : Layout) (v : RootValid (leafLayout L))
    (hLeft : L.left+leftRows L*(2*L.halfPrecision)≤L.buffer)
    (hRight : L.right+rightRows L*(2*L.halfPrecision)≤L.buffer)
    (hWeights : L.weights+2*(L.alpha*L.weightCount)≤L.buffer)
    (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s) :
    ∃ ticks t,execute (packedLeafProgram K scheme) ticks s=some t ∧ Halted (packedLeafProgram K scheme) t ∧
      t.pc=address K scheme 2 ∧ ticks≤closedClock K q R L ∧ Ready L t ∧ t.indices 24100=L.beta ∧
      PackedUpdated L s.memory t.memory ∧
      (∀ z,z<L.buffer → t.memory z=s.memory z) ∧
      NLAFFTClientBatchedCorePackedLeafData.MemoryFrame K q R L s.memory t.memory ∧
      (∀ i,25200 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  have hi0 : Inputs L initial :=
    ⟨hi.order_eq,hi.alpha_eq,hi.beta_eq,hi.channels_eq,hi.precision_eq,hi.weightCount_eq,
      hi.outputCount_eq,hi.shift_eq,hi.mode_eq,hi.weights_eq,hi.left_eq,hi.right_eq,
      hi.output_eq,hi.buffer_eq,hi.arena_eq⟩
  obtain ⟨tr,a,er,hr,_,cr,ready,ia,copies,mr,ir,rr⟩:=
    repackProgram_correct L hLeft hRight initial rfl hi0
  have hp0 : s.pc=address K scheme 0 :=by simpa [address] using hpc
  have er':=execute_call K scheme 0 1 _ (by decide) rfl s a hp0 tr er hr
  let u:=callResult K scheme 0 1 a
  let second : MachineState:={u with pc:=0}
  have hi1 : Inputs (leafLayout L) second :=
    ⟨ia.order_eq,ia.alpha_eq,ia.beta_eq,ia.channels_eq,ia.precision_eq,ia.weightCount_eq,
      ia.outputCount_eq,ia.shift_eq,ia.mode_eq,ia.weights_eq,ia.left_eq,ia.right_eq,
      ia.output_eq,ia.buffer_eq,ia.arena_eq⟩
  obtain ⟨tl,b,el,hl,_,_,hs,cl,hu,ml,fl,il,rl⟩:=
    NLAFFTClientBatchedCoreLeafBatchLoopExecution.leafLoopProgram_correct K scheme hK hq (leafLayout L) v second rfl hi1
  have el':=execute_call K scheme 1 2 _ (by decide) rfl u b rfl tl el hl
  let t:=callResult K scheme 1 2 b
  have hReadyB : Ready L b := by
    apply ready_transfer L second b (ready_transfer L a second ready (fun _ _ => rfl))
    intro i his
    exact il i (by omega)
  have hRepackPrefix : ∀ z,z<L.buffer → a.memory z=s.memory z :=by
    intro z hz
    exact mr z (Or.inl hz)
  have hPrefix : ∀ z,z<L.buffer → t.memory z=s.memory z :=by
    intro z hz
    exact (ml z (lt_of_lt_of_le hz (fresh_le_leafBuffer L))).trans (hRepackPrefix z hz)
  refine ⟨(tr+1)+(tl+1),t,?_,program_halted K scheme t rfl,rfl,?_,
    ready_transfer L b t hReadyB (fun _ _ => rfl),hs,?_,hPrefix,?_,?_,?_⟩
  · rw [execute_add,er',Option.bind_some]
    exact el'
  · dsimp only [closedClock]
    omega
  · intro col k hk
    have h:=hu col k hk
    change outputValue L b.memory col.val k=outputValue L a.memory col.val k+
      (NLAFFTClientBatchedCoreLeafSourceAlgebra.sourceLeaf (leafLayout L) a.memory col).coeff k at h
    rw [sourceLeaf_from_copies L s.memory a.memory hWeights hRepackPrefix copies.1 copies.2 col,
      output_from_repack L s.memory a.memory (leafBuffer_le_output L v) mr col.val k] at h
    exact h
  · exact frame_of_parts K q R L s.memory a.memory t.memory mr fl
  · intro i his
    exact (il i (by omega)).trans (ir i his)
  · intro i his
    exact (rl i his).trans (rr i his)

end NLAFFTClientBatchedCorePackedLeafExecution
