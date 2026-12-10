module

public import SpectralRegularisation.Implementation.BatchedCoreStoppedControlFramesWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreStoppedLeafCall
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedCoreTwoProductData NLABatchedCoreStoppedProgram NLABatchedCoreStoppedCode
open NLABatchedCoreStoppedData NLABatchedCoreStoppedCache NLABatchedCoreStoppedArguments
open NLABatchedCoreStoppedControl NLABatchedCoreStoppedControlFrames
open NLABatchedCoreLeafRepackData NLABatchedCoreLeafRepackAlgebra
variable {q R : ℕ}

theorem leaf_call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 2 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (level g N shift vs ws : ℕ)
    (s : MachineState) (hp : s.pc=address K scheme 9)
    (hc : Progress L level g N shift vs ws s)
    (v : NLABatchedCoreLeafBatchData.RootValid (leafLayout (currentLayout L g N shift vs ws)))
    (hV : vs+2*(L.alpha*g*N) ≤ commonBuffer L)
    (hW : ws+2*(L.beta*g*N) ≤ commonBuffer L)
    (hU : L.weights+2*(L.alpha*L.weightCount) ≤ commonBuffer L) :
    ∃ ticks t,execute (stoppedProgram K scheme) ticks s=some t ∧ Halted (stoppedProgram K scheme) t ∧
      t.pc=address K scheme 11 ∧
      ticks ≤ NLABatchedCorePackedLeafData.closedClock K q R (currentLayout L g N shift vs ws)+17 ∧
      Progress L level g N shift vs ws t ∧
      (∀ col : Fin L.beta,∀ k<L.outputCount,
        NLABatchedCoreRhsBatchLoopInvariant.outputValue L t.memory col.val k=
          NLABatchedCoreRhsBatchLoopInvariant.outputValue L s.memory col.val k+
            (sourcePackedLeaf (currentLayout L g N shift vs ws) s.memory col).coeff k) ∧
      (∀ z,z<commonBuffer L → t.memory z=s.memory z) ∧
      NLABatchedCorePackedLeafData.MemoryFrame K q R (currentLayout L g N shift vs ws) s.memory t.memory ∧
      (∀ i,27000 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨a,ea,pa,ca,ma,ra,ia⟩:=setup_execute K scheme L level g N shift vs ws 9 10
    leafAssignments (by decide) rfl (Or.inr (Or.inr (Or.inr rfl))) s hp hc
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
    NLABatchedCorePackedLeafExecution.packedLeafProgram_correct K scheme hK hq LL v
      (by dsimp only [LL,currentLayout,NLABatchedCoreLeafRepackData.leftRows];nlinarith only [hV])
      (by dsimp only [LL,currentLayout,NLABatchedCoreLeafRepackData.rightRows];nlinarith only [hW])
      hU {a with pc:=0} rfl hi
  have hClock : NLABatchedCorePackedLeafData.closedClock K q R LL=
      NLABatchedCorePackedLeafData.closedClock K q R (currentLayout L g N shift vs ws) := rfl
  rw [hClock] at cl
  have hFrame : NLABatchedCorePackedLeafData.MemoryFrame K q R LL a.memory b.memory=
      NLABatchedCorePackedLeafData.MemoryFrame K q R (currentLayout L g N shift vs ws) a.memory b.memory := rfl
  rw [hFrame] at fb
  have ec:=execute_call K scheme 10 11 (NLABatchedCorePackedLeafProgram.packedLeafProgram K scheme)
    (by decide) rfl a b pa tl eb hb
  let t:=callResult K scheme 10 11 b
  have cb : Progress L level g N shift vs ws b :=
    progress_high_frame L level g N shift vs ws 25200 {a with pc:=0} b
      (progress_transfer L level g N shift vs ws a _ ca (fun _ _=>rfl)) (by decide) ib
  refine ⟨16+(tl+1),t,?_,program_halted K scheme t rfl,rfl,by omega,
    progress_transfer L level g N shift vs ws b t cb (fun _ _=>rfl),?_,?_,?_,?_,?_⟩
  · rw [execute_add,ea,Option.bind_some]
    exact ec
  · intro col k hk
    have hu:=ub col k hk
    change NLABatchedCoreRhsBatchLoopInvariant.outputValue L b.memory col.val k=
      NLABatchedCoreRhsBatchLoopInvariant.outputValue L a.memory col.val k+
        (sourcePackedLeaf (currentLayout L g N shift vs ws) a.memory col).coeff k at hu
    rw [ma] at hu
    exact hu
  · intro z hz
    exact (mb z hz).trans (congrFun ma z)
  · change NLABatchedCorePackedLeafData.MemoryFrame K q R (currentLayout L g N shift vs ws) s.memory b.memory
    simpa only [ma] using fb
  · intro i his
    change b.indices i=s.indices i
    rw [ib i (by omega),ia]
    apply run_index_outside
    intro a ha
    have hw : ∀ a∈leafAssignments,destination a<27000 := by simp [leafAssignments,destination]
    have hd:=hw a ha
    omega
  · intro i his
    exact (rb i his).trans (congrFun ra i)

end NLABatchedCoreStoppedLeafCall
