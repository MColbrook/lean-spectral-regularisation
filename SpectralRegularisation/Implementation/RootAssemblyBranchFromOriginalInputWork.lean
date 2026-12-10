module

public import SpectralRegularisation.Implementation.RootAssemblyRestoreBranchInputWork
public import SpectralRegularisation.Implementation.RootAssemblyReturnSwitchWork
public import SpectralRegularisation.Implementation.RootAssemblyEmitBranchWordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootAssemblyPrivateDescent
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
  NLARootAssemblyPrivateArena NLARootAssemblyPrivateReturn

def choosePublic (pilot:Program) (flag:ℕ) (yes no:Program):Program:=
  sequenceProgram (sequenceProgram (selectProgram pilot) branchInput)
    (sequenceProgram (switchProgram (bank 0 flag) (instructions 1 0 yes) (instructions 1 0 no)) emitBranch)

def publicChoiceTicks (n tp tc:ℕ):ℕ:=
  (6*NLALiteralInputCopy.length n+17+3*tp)+1+(branchInputArgs.length+1+(6*NLALiteralInputCopy.length n+3))+1+
    (2+3*tc+1+(emitBranchArgs.length+1+(6*words n+3)))

/-- One ordinary Challenge program first runs the real pilot, reads its
flag, then executes the chosen entire program on a fresh copy of exactly the
same input. Its public output is byte-for-byte the chosen decoded answer. -/
theorem choose_public_run {n tp tc flag:ℕ} (A:CMatrix n) (δ:ℝ) (pilot yes no:Program) (raw out:MachineState)
    (pilotRun:execute pilot tp (initialState n A δ)=some raw) (pilotHalt:Halted pilot raw) (dimension:raw.indices 0=n)
    (childRun:execute (if 0<raw.indices flag then yes else no) tc (initialState n A δ)=some out)
    (childHalt:Halted (if 0<raw.indices flag then yes else no) out):
    ∃ f,execute (choosePublic pilot flag yes no) (publicChoiceTicks n tp tc) (initialState n A δ)=some f ∧
      Halted (choosePublic pilot flag yes no) f ∧ decodeOutput n f.memory=decodeOutput n out.memory:=by
  let a:=NLALiteralInputCopy.length n
  let code:=if 0<raw.indices flag then yes else no
  obtain ⟨ready,pil,hpil,v,lanes⟩:=protected_pilot A δ pilot raw pilotRun pilotHalt
  obtain ⟨fresh,er,hr,sc,it⟩:=restore_branch_input A δ dimension v (lanes 1 (by decide))
  have sim:Sim 1 (a+1) fresh.memory (initialState n A δ) (switchState fresh):=switch_sim sc
  obtain ⟨g,eg,hg,ret,hold⟩:=run_private 1 a code (initialState n A δ) (switchState fresh) out tc sim childRun childHalt
  have dfg:g.indices (bank 0 0)=n:=by
    calc
      _ = (switchState fresh).indices (bank 0 0):=(hold 0 (by decide)).indices 0
      _ = fresh.indices (bank 0 0):=by simp [switchState,bank]
      _ = n:=(it 0).trans dimension
  let sw:=switchProgram (bank 0 flag) (instructions 1 0 yes) (instructions 1 0 no)
  have other:bank 0 flag≠13:=by unfold bank;omega
  have chosen:∃ h:ℕ,execute sw (2+3*tc) {fresh with pc:=0}=some (relocateState h g) ∧ Halted sw (relocateState h g):=by
    by_cases pos:0<raw.indices flag
    · have selected:code=yes:=if_pos pos
      rw [selected] at eg hg
      have r:=switch_positive (bank 0 flag) _ (instructions 1 0 no) other (by rw [it flag];exact pos) eg hg
      exact ⟨2,r⟩
    · have selected:code=no:=if_neg pos
      rw [selected] at eg hg
      have r:=switch_zero (bank 0 flag) (instructions 1 0 yes) _ other (by rw [it flag];omega) eg hg
      exact ⟨_,r⟩
  obtain ⟨h,ec,hc⟩:=chosen
  obtain ⟨endState,ew,hw,decoded⟩:=emit_branch_public dfg ret
  have firstRun:=execute_sequence (selectProgram pilot) branchInput _ ready fresh _ _ pil hpil er
  have firstHalt:=halted_sequence (selectProgram pilot) branchInput fresh hr
  have both:=execute_sequence sw emitBranch {fresh with pc:=0} (relocateState h g) endState _ _ ec hc ew
  have bothH:=halted_sequence sw emitBranch endState hw
  have all:=execute_sequence (sequenceProgram (selectProgram pilot) branchInput) (sequenceProgram sw emitBranch)
    (initialState n A δ) _ _ _ _ firstRun firstHalt both
  exact ⟨_,all,halted_sequence _ _ _ bothH,decoded⟩
end NLARootAssemblyPrivateDescent
end
