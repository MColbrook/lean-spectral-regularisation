module

public import SpectralRegularisation.Implementation.RootAssemblyRFreezeAndTransposeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

theorem both_transposes_restore_left (a:MachineState) (pc:a.pc=0) (n:ℕ)
    (dim:a.indices 178100=n) (right:a.indices 178241+2*(n*n)≤a.indices 31)
    (left:a.indices 178111+2*(n*n)≤a.indices 31) {t:ℕ} {out:MachineState}
    (run:execute copyBothRRowMajor t a=some out) (hh:Halted copyBothRRowMajor out):out.indices 178111=a.indices 178111:=by
  obtain ⟨u,g,e,h,_,_,top,bank,_,_,_,ix,_,_⟩:=right_r_to_row_major a pc n dim right
  let c:MachineState:={g with pc:=0}
  have nword:c.indices 178100=n:=(ix _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans dim
  obtain ⟨v,y,e2,h2,_,_,_,_,_,keep,_,_⟩:=dense_r_to_row_major c rfl n nword
    (by change g.indices 178111+_≤g.indices 31;rw [bank,top];omega)
  let z:MachineState:={y with pc:=0}
  obtain ⟨last,hl,_⟩:=program_correct publishLeftRRowMajor z rfl
  have full:=execute_sequence _ _ _ _ _ _ _ e h (execute_sequence _ _ _ _ _ _ _ e2 h2 last)
  have eq:out=_:=(execute_halted_trace_unique _ _ _ _ _ _ run full hh (halted_sequence _ _ _ (halted_sequence _ _ _ hl))).2
  rw [eq]
  exact (run_index_outside publishLeftRRowMajor z 178111 (by decide)).trans
    ((keep _ (by decide) (by decide) (by decide)).trans bank)

theorem prepared_transposes_restore_left (a:MachineState) (pc:a.pc=0) (n:ℕ)
    (dim:a.indices 180000=n) (right:a.indices 178241+2*(n*n)≤a.indices 31) (left:a.indices 178111+2*(n*n)≤a.indices 31)
    {t:ℕ} {f:MachineState} (run:execute prepareObservedR t a=some f) (halt:Halted prepareObservedR f):
    f.indices 178111=a.indices 178111:=by
  obtain ⟨go,hh,_⟩:=program_correct routeObservedR a pc
  let c:MachineState:={NLANaturalIndexCode.run routeObservedR a with pc:=0}
  have nword:c.indices 178100=n:=by simp [c,routeObservedR,freezeDescriptorFloor,NLANaturalIndexCode.run,applyAssignment,destination,value,dim]
  have keep(i:ℕ)(ok:i∉routeObservedR.map destination):c.indices i=a.indices i:=by
    change (NLANaturalIndexCode.run routeObservedR a).indices i=a.indices i
    apply run_index_outside;intro x hx h;exact ok (List.mem_map.mpr ⟨x,hx,h.symm⟩)
  have ar:c.indices 178241+2*(n*n)≤c.indices 31:=by rw [keep 178241 (by decide),keep 31 (by decide)];exact right
  have al:c.indices 178111+2*(n*n)≤c.indices 31:=by rw [keep 178111 (by decide),keep 31 (by decide)];exact left
  obtain ⟨u,g,e,h,_⟩:=both_r_to_row_major c rfl n nword ar al
  have eq: f=_:=(execute_halted_trace_unique _ _ _ _ _ _ run (execute_sequence _ _ _ _ _ _ _ go hh e) halt (halted_sequence _ _ _ h)).2
  rw [eq];exact (both_transposes_restore_left c rfl n nword ar al e h).trans (keep _ (by decide))
end NLARootBatch.TriangularPreparation
end
