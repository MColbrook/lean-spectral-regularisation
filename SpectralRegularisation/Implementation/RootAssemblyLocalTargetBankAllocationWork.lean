module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetBankLayoutWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
def allocateLocalBanks:=sequenceProgram (program widthArgs) (program arrangeBanks)
theorem allocate_local_banks(a:MachineState)(pc:a.pc=0):
    let n:=a.indices 180000
    let m:=localWidth (a.indices 190302) (a.indices 190379) (a.indices 187430) (a.indices 187440)
    let C:=coefficientWords n m
    let G:=gramWords n m
    ∃ f,execute allocateLocalBanks 22 a=some f ∧ Halted allocateLocalBanks f ∧
      f.indices 187500=m ∧ f.indices 187515=n ∧ f.indices 191410=max (a.indices 187430) (a.indices 187440) ∧
      f.indices 187530=a.indices 31 ∧ f.indices 187531=a.indices 31+C ∧ f.indices 187532=a.indices 31+C+G ∧
      f.indices 187533=a.indices 31+C+G+C ∧ f.indices 31=a.indices 31+C+G+C+G ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀ i, i∉[31,187500,187515,187530,187531,187532,187533,191410] → (i < 193101 ∨ 193111 < i) → f.indices i=a.indices i:=by
  intro n m C G
  let b:=run widthArgs a
  let c:MachineState:={b with pc:=0}
  let g:=run arrangeBanks c
  have hb:=program_correct widthArgs a pc
  have hg:=program_correct arrangeBanks c rfl
  have wa:=local_width_args a
  have cfg:=arranged_banks c
  obtain ⟨max0,q0,blocks,w0,n0,fr⟩:=wa
  change c.indices 187500=m at w0
  change c.indices 187515=n at n0
  change c.indices 31=a.indices 31 at fr
  obtain ⟨p1,p2,p3,p4,endp⟩:=cfg
  have out (i:ℕ)(safe:i∉[31,187530,187531,187532,187533,193108,193109,193110,193111]):g.indices i=c.indices i:=by
    apply run_index_outside;simp [arrangeBanks,destination];simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe;omega
  let f:=relocateState (program widthArgs).length g
  refine ⟨f,execute_sequence _ _ _ _ _ _ _ hb.1 hb.2.1 hg.1,halted_sequence _ _ _ hg.2.1,
    (out 187500 (by decide)).trans w0,(out 187515 (by decide)).trans n0,(out 191410 (by decide)).trans max0,
    p1.trans fr,?_,?_,?_,?_,(run_memory _ _).trans (run_memory _ _),(run_reals _ _).trans (run_reals _ _),?_⟩
  · change g.indices 187531=_;simpa only [fr,n0,w0] using p2
  · change g.indices 187532=_;simpa only [fr,n0,w0] using p3
  · change g.indices 187533=_;simpa only [fr,n0,w0] using p4
  · change g.indices 31=_;simpa only [fr,n0,w0] using endp
  · intro i safe bounds
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
    apply (out i (by simp;omega)).trans
    change (run widthArgs a).indices i=a.indices i
    apply run_index_outside;simp [widthArgs,destination];omega
end NLARootBatch.LocalTarget
end
