module

/- Attributed source port of BatchedCoreStoppedLeafCallWork; original pinned source SHA256 3ed129826c3f1beebf24cfd98d6c102d2e902b2027f7097b10a5f54778605069. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedControlFramesWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedLeafCall
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedProgram NLAFFTClientBatchedCoreStoppedCode
open NLAFFTClientBatchedCoreStoppedData NLAFFTClientBatchedCoreStoppedCache NLAFFTClientBatchedCoreStoppedArguments
open NLAFFTClientBatchedCoreStoppedControl NLAFFTClientBatchedCoreStoppedControlFrames
open NLAFFTClientBatchedCoreLeafRepackData NLAFFTClientBatchedCoreLeafRepackAlgebra
variable {q R : ℕ}

private theorem clock_set_mode (K q R mode : ℕ) (T : Layout) :
    NLAFFTClientBatchedCorePackedLeafData.closedClock K q R {T with mode := mode} =
      NLAFFTClientBatchedCorePackedLeafData.closedClock K q R T := by rfl

private theorem frame_set_mode (K q R mode : ℕ) (T : Layout) (s t : ℕ → ℝ) :
    NLAFFTClientBatchedCorePackedLeafData.MemoryFrame K q R {T with mode := mode} s t =
      NLAFFTClientBatchedCorePackedLeafData.MemoryFrame K q R T s t := by rfl

private theorem charge_leaf_clock (ticks bound : ℕ) (h : ticks ≤ bound) :
    16+(ticks+1) ≤ bound+17 := by omega

private theorem leaf_setup_block (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    block K scheme 9 = call K scheme 9 10 (program leafAssignments) := by rfl

private theorem leaf_program_block (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) :
    block K scheme 10 = call K scheme 10 11
      (NLAFFTClientBatchedCorePackedLeafProgram.packedLeafProgram K scheme) := by rfl

private theorem packed_updated_mode (T : Layout) (mode : ℕ) (old new : ℕ → ℝ)
    (h : NLAFFTClientBatchedCorePackedLeafExecution.PackedUpdated {T with mode := mode} old new) :
    NLAFFTClientBatchedCorePackedLeafExecution.PackedUpdated T old new := by
  intro col k hk
  exact h col k hk

private theorem packed_updated_current (L : Layout) (g N shift vs ws : ℕ) (old new : ℕ → ℝ)
    (h : NLAFFTClientBatchedCorePackedLeafExecution.PackedUpdated (currentLayout L g N shift vs ws) old new) :
    ∀ col : Fin L.beta, ∀ k < L.outputCount,
      NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L new col.val k =
        NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L old col.val k+
          (sourcePackedLeaf (currentLayout L g N shift vs ws) old col).coeff k := by
  intro col k hk
  exact h col k hk

private theorem updated_memory_transfer (T : Layout) (mode : ℕ) (old source new : ℕ → ℝ)
    (he : old=source)
    (h : NLAFFTClientBatchedCorePackedLeafExecution.PackedUpdated {T with mode:=mode} old new) :
    NLAFFTClientBatchedCorePackedLeafExecution.PackedUpdated T source new := by
  cases he
  exact packed_updated_mode T mode old new h

private theorem frame_memory_transfer (K q R : ℕ) (T : Layout) (old source new : ℕ → ℝ)
    (he : old=source)
    (h : NLAFFTClientBatchedCorePackedLeafData.MemoryFrame K q R T old new) :
    NLAFFTClientBatchedCorePackedLeafData.MemoryFrame K q R T source new := by
  cases he
  exact h

private theorem call_memory (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (b next : ℕ) (s : MachineState) : (callResult K scheme b next s).memory=s.memory := by rfl

theorem leaf_call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 32 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (level g N shift vs ws : ℕ)
    (s : MachineState) (hp : s.pc=address K scheme 9)
    (hc : Progress L level g N shift vs ws s)
    (v : NLAFFTClientBatchedCoreLeafBatchData.RootValid (leafLayout (currentLayout L g N shift vs ws)))
    (hV : vs+2*(L.alpha*g*N) ≤ commonBuffer L)
    (hW : ws+2*(L.beta*g*N) ≤ commonBuffer L)
    (hU : L.weights+2*(L.alpha*L.weightCount) ≤ commonBuffer L) :
    ∃ ticks t,execute (stoppedProgram K scheme) ticks s=some t ∧ Halted (stoppedProgram K scheme) t ∧
      t.pc=address K scheme 11 ∧
      ticks ≤ NLAFFTClientBatchedCorePackedLeafData.closedClock K q R (currentLayout L g N shift vs ws)+17 ∧
      Progress L level g N shift vs ws t ∧
      (∀ col : Fin L.beta,∀ k<L.outputCount,
        NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L t.memory col.val k=
          NLAFFTClientBatchedCoreRhsBatchLoopInvariant.outputValue L s.memory col.val k+
            (sourcePackedLeaf (currentLayout L g N shift vs ws) s.memory col).coeff k) ∧
      (∀ z,z<commonBuffer L → t.memory z=s.memory z) ∧
      NLAFFTClientBatchedCorePackedLeafData.MemoryFrame K q R (currentLayout L g N shift vs ws) s.memory t.memory ∧
      (∀ i,27000 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨a,ea,pa,ca,ma,ra,ia⟩:=setup_execute K scheme L level g N shift vs ws 9 10
    leafAssignments (by decide) (leaf_setup_block K scheme) (Or.inr (Or.inr (Or.inr rfl))) s hp hc
  change execute (stoppedProgram K scheme) 16 s=some a at ea
  let LL : Layout:={currentLayout L g N shift vs ws with mode:=1}
  have hc0 : Progress L level g N shift vs ws {s with pc:=0} :=
    progress_transfer L level g N shift vs ws s _ hc (fun _ _=>rfl)
  have hv:=leaf_values L level g N shift vs ws {s with pc:=0} hc0
  have hi : Inputs LL {a with pc:=0} := by
    constructor <;> simp only [ia]
    · exact hv.order_eq
    · exact hv.alpha_eq
    · exact hv.beta_eq
    · exact hv.channels_eq
    · exact hv.precision_eq
    · exact hv.weightCount_eq
    · exact hv.outputCount_eq
    · exact hv.shift_eq
    · exact hv.mode_eq
    · exact hv.weights_eq
    · exact hv.left_eq
    · exact hv.right_eq
    · exact hv.output_eq
    · exact hv.buffer_eq
    · exact hv.arena_eq
  obtain ⟨tl,b,eb,hb,_,cl,_,_,ub,mb,fb,ib,rb⟩:=
    NLAFFTClientBatchedCorePackedLeafExecution.packedLeafProgram_correct K scheme hK hq LL v
      (by dsimp only [LL,currentLayout,NLAFFTClientBatchedCoreLeafRepackData.leftRows];nlinarith only [hV])
      (by dsimp only [LL,currentLayout,NLAFFTClientBatchedCoreLeafRepackData.rightRows];nlinarith only [hW])
      hU {a with pc:=0} rfl hi
  have hClock : NLAFFTClientBatchedCorePackedLeafData.closedClock K q R LL=
      NLAFFTClientBatchedCorePackedLeafData.closedClock K q R (currentLayout L g N shift vs ws) :=
    clock_set_mode K q R 1 (currentLayout L g N shift vs ws)
  rw [hClock] at cl
  have hFrame : NLAFFTClientBatchedCorePackedLeafData.MemoryFrame K q R LL a.memory b.memory=
      NLAFFTClientBatchedCorePackedLeafData.MemoryFrame K q R (currentLayout L g N shift vs ws) a.memory b.memory :=
    frame_set_mode K q R 1 (currentLayout L g N shift vs ws) a.memory b.memory
  rw [hFrame] at fb
  have ec:=execute_call K scheme 10 11 (NLAFFTClientBatchedCorePackedLeafProgram.packedLeafProgram K scheme)
    (by decide) (leaf_program_block K scheme) a b pa tl eb hb
  let t:=callResult K scheme 10 11 b
  have cb : Progress L level g N shift vs ws b :=
    progress_high_frame L level g N shift vs ws 25200 {a with pc:=0} b
      (progress_transfer L level g N shift vs ws a _ ca (fun _ _=>rfl)) (by decide) ib
  refine ⟨16+(tl+1),t,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·
      exact NLAScalarTrialSelector.execute_trans (stoppedProgram K scheme) 16 (tl+1) s a t ea ec
  ·
      exact program_halted K scheme t rfl
  ·
      rfl
  ·
      exact charge_leaf_clock tl _ cl
  ·
      exact progress_transfer L level g N shift vs ws b t cb (fun _ _=>rfl)
  ·
      intro col k hk
      dsimp only [t]
      rw [call_memory]
      have hmode := updated_memory_transfer (currentLayout L g N shift vs ws) 1 a.memory s.memory b.memory ma ub
      exact packed_updated_current L g N shift vs ws s.memory b.memory hmode col k hk
  ·
      intro z hz
      exact (mb z hz).trans (congrFun ma z)
  ·
      dsimp only [t]
      rw [call_memory]
      exact frame_memory_transfer K q R (currentLayout L g N shift vs ws) a.memory s.memory b.memory ma fb
  ·
      intro i his
      change b.indices i=s.indices i
      rw [ib i (by omega),ia]
      apply run_index_outside
      intro a ha
      have hw : ∀ a∈leafAssignments,destination a<27000 := by simp [leafAssignments,destination]
      have hd:=hw a ha
      omega
  ·
      intro i his
      exact (rb i his).trans (congrFun ra i)

end NLAFFTClientBatchedCoreStoppedLeafCall
