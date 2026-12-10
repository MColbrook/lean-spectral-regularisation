module

public import SpectralRegularisation.Implementation.BatchedCoreStoppedControlFramesWork

@[expose] public section

/-! Actual lower branch inside the single static stopped program. The local
capacity premise is discharged from the root storage bounds in the whole
controller; it supplies no trace, intermediate coefficient table or clock. -/
noncomputable section
namespace NLABatchedCoreStoppedLowerCall
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedCoreTwoProductData NLABatchedCoreStoppedProgram NLABatchedCoreStoppedCode
open NLABatchedCoreStoppedData NLABatchedCoreStoppedCache NLABatchedCoreStoppedArguments
open NLABatchedCoreStoppedControl NLABatchedCoreStoppedControlFrames
variable {q R : ℕ}

theorem lower_call (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R) (hK : 2 ≤ K) (hq : 2 ≤ q)
    (L : Layout) (level g h shift vs ws : ℕ)
    (s : MachineState) (hp : s.pc=address K scheme 4)
    (hc : Progress L level g (2*h) shift vs ws s) (hh : s.indices 1611=h)
    (v : NLABatchedCoreSharedLowerExecution.Valid (lowerLayout L g h shift vs ws)) :
    ∃ ticks t,execute (stoppedProgram K scheme) ticks s=some t ∧ t.pc=address K scheme 6 ∧
      ticks ≤ NLABatchedCoreSharedLowerExecution.sharedClock K q R (lowerLayout L g h shift vs ws)+18 ∧
      Progress L level g (2*h) shift vs ws t ∧ t.indices 26027=h ∧
      (∀ col : Fin L.beta,∀ k<L.outputCount,
        NLABatchedCoreRhsBatchLoopInvariant.outputValue L t.memory col.val k=
          NLABatchedCoreRhsBatchLoopInvariant.outputValue L s.memory col.val k+
            (NLABatchedCoreLowerSourceIdentity.sourceLower (lowerLayout L g h shift vs ws) s.memory col).coeff k) ∧
      (∀ z,z<commonBuffer L → t.memory z=s.memory z) ∧
      NLABatchedCoreSharedLowerExecution.MemoryFrame K q R (lowerLayout L g h shift vs ws) s.memory t.memory ∧
      (∀ i,27000 ≤ i → t.indices i=s.indices i) ∧ (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨a,ea,pa,ca,ma,ra,ia⟩:=setup_execute K scheme L level g (2*h) shift vs ws 4 5
    lowerAssignments (by decide) rfl (Or.inr (Or.inl rfl)) s hp hc
  change execute (stoppedProgram K scheme) 17 s=some a at ea
  have hc0 : Progress L level g (2*h) shift vs ws {s with pc:=0} :=
    progress_transfer L level g (2*h) shift vs ws s _ hc (fun _ _=>rfl)
  have hv:=lower_values L level g (2*h) shift vs ws h {s with pc:=0} hc0 hh
  have hi : Inputs (lowerLayout L g h shift vs ws) {a with pc:=0} := by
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
  have haSaved : a.indices 26027=h := by
    rw [ia]
    exact lower_saved_half h {s with pc:=0} hh hc.root.zero_eq
  obtain ⟨tl,b,eb,hb,_,_,_,cl,ub,mb,fb,ib,rb⟩:=
    NLABatchedCoreLowerSourceIdentity.sharedLowerProgram_source_correct K scheme hK hq
      (lowerLayout L g h shift vs ws) rfl {a with pc:=0} rfl hi v
  have ec:=execute_call K scheme 5 6
    (NLABatchedCoreSharedLowerProgram.sharedLowerProgram K scheme) (by decide) rfl a b pa tl eb hb
  let t:=callResult K scheme 5 6 b
  have cb : Progress L level g (2*h) shift vs ws b :=
    progress_high_frame L level g (2*h) shift vs ws 22100 {a with pc:=0} b
      (progress_transfer L level g (2*h) shift vs ws a _ ca (fun _ _=>rfl)) (by decide) ib
  refine ⟨17+(tl+1),t,?_,rfl,by omega,
    progress_transfer L level g (2*h) shift vs ws b t cb (fun _ _=>rfl),?_,?_,?_,?_,?_,?_⟩
  · rw [execute_add,ea,Option.bind_some]
    exact ec
  · exact (ib 26027 (by decide)).trans haSaved
  · intro col k hk
    have hu:=ub col k hk
    change NLABatchedCoreRhsBatchLoopInvariant.outputValue L b.memory col.val k=
      NLABatchedCoreRhsBatchLoopInvariant.outputValue L a.memory col.val k+
        (NLABatchedCoreLowerSourceIdentity.sourceLower (lowerLayout L g h shift vs ws) a.memory col).coeff k at hu
    rw [ma] at hu
    exact hu
  · intro z hz
    exact (mb z hz).trans (congrFun ma z)
  · change NLABatchedCoreSharedLowerExecution.MemoryFrame K q R (lowerLayout L g h shift vs ws) s.memory b.memory
    simpa only [ma] using fb
  · intro i his
    change b.indices i=s.indices i
    rw [ib i (by omega),ia]
    apply run_index_outside
    intro a ha
    have hw : ∀ a∈lowerAssignments,destination a<27000 := by simp [lowerAssignments,destination]
    have hd:=hw a ha
    omega
  · intro i his
    exact (rb i his).trans (congrFun ra i)

end NLABatchedCoreStoppedLowerCall
