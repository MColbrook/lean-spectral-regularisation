module

public import SpectralRegularisation.Implementation.RootRecurrentRawSelectorWork

@[expose] public section

/-! The second selector appends scratch space beyond all five input arrays.
Their physical addresses and contents survive its execution. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecurrentSelector
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLARootIndividualReference
  NLARootReferenceContinuation NLALocalIterationCandidateStatisticsData
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientStoredCandidatePrefix NLABalancedRecoveryStageSequence

abbrev referencePort (i : ℕ) := i∈[0,118000,120001,120002,120003,120004]

structure Frame (a f : MachineState) : Prop where
  old_memory : Prefix (a.indices 31) a f
  grows : a.indices 31≤f.indices 31
  ports : ∀ i,referencePort i → f.indices i=a.indices i

theorem stats_frame {a f : MachineState} {n t : ℕ} (dim : a.indices 0=n) (live : StoredSpans n a.indices)
    (ex : execute statsCode t {a with pc:=0}=some f) (hh : Halted statsCode f) : Frame a f := by
  let b:={prepared a with pc:=0}
  obtain ⟨px,pw,n0,fr,mem,regs⟩:=setup_abi a
  have bn : b.indices 0=n:=n0.trans dim
  have pre31 : b.indices 31=a.indices 31:=fr
  have lx : b.indices 15+2*(b.indices 0*b.indices 0)≤b.indices 31:=by
    change (prepared a).indices 15+2*(b.indices 0*b.indices 0)≤(prepared a).indices 31
    rw [px,bn,fr];simpa only [Nat.mul_assoc] using live.right
  have lw : b.indices 16+2*(b.indices 0*b.indices 0)≤b.indices 31:=by
    change (prepared a).indices 16+2*(b.indices 0*b.indices 0)≤(prepared a).indices 31
    rw [pw,bn,fr];simpa only [Nat.mul_assoc] using live.inverse
  obtain ⟨k,c,ec,hc,_,_,r⟩:=NLALocalIterationCandidateStatisticsExecution.statisticsProgram_correct b rfl lx lw
  have init:=program_correct setup {a with pc:=0} rfl
  have run:=execute_sequence _ _ _ _ _ _ _ init.1 init.2.1 ec
  have hold:=halted_sequence (program setup) _ c hc
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ ex run hh hold).2
  rw [eq]
  refine ⟨?_,?_,?_⟩
  · intro j hj;exact (r.memory j (Or.inl (pre31 ▸ hj))).trans (congrFun mem j)
  · change _≤c.indices 31
    rw [r.frontier,pre31]
    simp only [finalEnd,pairingBase,betaBase,alphaBase,transposeBase];omega
  · intro i hi
    simp only [referencePort,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact r.dimension.trans n0
    all_goals
      apply Eq.trans (r.indices _ (by decide) (Or.inr (by decide)) (Or.inr (by decide)))
      rfl

theorem frame_spans {a f : MachineState} {n : ℕ} (h : Frame a f) (live : StoredSpans n a.indices) : StoredSpans n f.indices := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [h.ports 120001 (by decide)];exact live.current.trans h.grows
  · rw [h.ports 120002 (by decide)];exact live.right.trans h.grows
  · rw [h.ports 120003 (by decide)];exact live.inverse.trans h.grows
  · rw [h.ports 120004 (by decide)];exact live.nodes.trans h.grows
  · rw [h.ports 118000 (by decide)];exact live.proxy.trans h.grows

end NLARootRecurrentSelector
end
