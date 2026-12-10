module

public import SpectralRegularisation.Implementation.RootBatchExecutedTaxicabCountWork

@[expose] public section

/-! The two executed parts of the fast count preserve the low candidate
ports used by the subsequent source correction. Proof replay of the same
deterministic trace is independent of the runtime bound. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

theorem fast_count_low_ports {n : ℕ} (a : MachineState) (pc : a.pc=0) (dim : a.indices 0=n)
    (hn : 2≤n) (nodes : a.indices 114001+2*n≤a.indices 31)
    (alpha : a.indices 114002+2*n≤a.indices 31) (beta : a.indices 114003+2*n≤a.indices 31)
    (positive : ∀ i:Fin n, 0<NLAFastL1Nearest.gap n a.memory (a.indices 114001) i.val)
    {t : ℕ} {f : MachineState} (run : execute fastCountProgram t a=some f) (halt : Halted fastCountProgram f) :
    ∀ q,q<24 → f.indices q=a.indices q := by
  obtain ⟨tt,b,ex,hb,_,base,top,gaps,_,ports,_⟩:=
    NLAFastL1RawRoot.rawProgram_correct a pc (dim ▸ hn) (dim ▸ nodes)
  rw [dim] at top gaps
  let c:={b with pc:=0}
  have cn : c.indices 0=n:=(ports _ (by decide) (by decide)).trans dim
  have ca : c.indices 114002=a.indices 114002:=ports _ (by decide) (by decide)
  have cb : c.indices 114003=a.indices 114003:=ports _ (by decide) (by decide)
  have live : NLARootBatchTaxicabCount.Inputs c:=by
    refine ⟨?_,?_,?_,?_⟩
    · change c.indices 114002+2*c.indices 0≤b.indices 31
      rw [ca,cn,top];omega
    · change c.indices 114003+2*c.indices 0≤b.indices 31
      rw [cb,cn,top];omega
    · change b.indices 114300+c.indices 0≤b.indices 31
      rw [cn,base,top];omega
    · intro j hj
      let i : Fin n:=⟨j,cn ▸ hj⟩
      change b.memory (b.indices 114300+j)≠0
      rw [gaps j i.isLt]
      exact (positive i).ne'
  obtain ⟨u,last,ee,hl,_,_,_,_,_,_,ix,_⟩:=NLARootBatchTaxicabCount.count_program_correct c rfl live
  have all:=execute_sequence _ _ _ _ _ _ _ ex hb ee
  have same:=(execute_halted_trace_unique _ _ _ _ _ _ all run (halted_sequence _ _ _ hl) halt).2
  intro q hq
  rw [←same]
  change last.indices q=a.indices q
  exact (ix q (by omega) (by unfold NLARootBatchTaxicabCount.protectedIndex;omega)).trans
    (ports q (by omega) (Or.inl (by omega)))

end NLARootBatch
end
