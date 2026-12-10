module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetBankAllocationWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetZeroBanksWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
def targetCoefficientsPort (side:Bool):ℕ:=if side then 187532 else 187530
def targetGramPort (side:Bool):ℕ:=if side then 187533 else 187531
def sideBankArgs(side:Bool):List Assignment:=[.literal 193108 0,.literal 193109 2,.mul 193110 187515 187500,
  .mul 193110 193109 193110,.mul 193111 193110 187500,.add (targetCoefficientsPort side) 31 193108,
  .add (targetGramPort side) (targetCoefficientsPort side) 193110,.add 31 (targetGramPort side) 193111]
def allocateSideBanks(side:Bool):=sequenceProgram (program widthArgs) (program (sideBankArgs side))
theorem arranged_side_banks (side:Bool)(a:MachineState):
    let f:=run (sideBankArgs side) a
    let C:=coefficientWords (a.indices 187515) (a.indices 187500)
    let G:=gramWords (a.indices 187515) (a.indices 187500)
    f.indices (targetCoefficientsPort side)=a.indices 31 ∧ f.indices (targetGramPort side)=a.indices 31+C ∧
      f.indices 31=a.indices 31+C+G ∧
      (∀ i,i≠31 → i≠targetCoefficientsPort side → i≠targetGramPort side → i < 193108 ∨ 193111 < i → f.indices i=a.indices i):=by
  intro f C G
  have keep(i:ℕ)(top:i≠31)(co:i≠targetCoefficientsPort side)(gr:i≠targetGramPort side)(bounds:i < 193108 ∨ 193111 < i):
      f.indices i=a.indices i:=by
    apply run_index_outside (sideBankArgs side) a i
    intro op hit bad
    have outside:i∉(sideBankArgs side).map destination:=by simp [sideBankArgs,destination];omega
    exact outside (List.mem_map.mpr ⟨op,hit,bad.symm⟩)
  refine ⟨?_,?_,?_,keep⟩ <;>cases side <;>simp [C,G,f,sideBankArgs,targetCoefficientsPort,targetGramPort,run,applyAssignment,destination,value,coefficientWords,gramWords]
theorem allocate_side_banks(side:Bool)(a:MachineState)(pc:a.pc=0):
    let n:=a.indices 180000
    let m:=localWidth (a.indices 190302) (a.indices 190379) (a.indices 187430) (a.indices 187440)
    let C:=coefficientWords n m
    let G:=gramWords n m
    ∃ f,execute (allocateSideBanks side) 20 a=some f ∧ Halted (allocateSideBanks side) f ∧
      f.indices 187500=m ∧ f.indices 187515=n ∧ f.indices 191410=max (a.indices 187430) (a.indices 187440) ∧
      f.indices (targetCoefficientsPort side)=a.indices 31 ∧ f.indices (targetGramPort side)=a.indices 31+C ∧
      f.indices 31=a.indices 31+C+G ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀ i,i∉[31,187500,187515,191410] → i≠targetCoefficientsPort side → i≠targetGramPort side →
        i < 193101 ∨ 193111 < i → f.indices i=a.indices i:=by
  intro n m C G
  let c:MachineState:={run widthArgs a with pc:=0}
  let f:=run (sideBankArgs side) c
  have enter:=program_correct widthArgs a pc
  have alloc:=program_correct (sideBankArgs side) c rfl
  obtain ⟨mx,_,_,w,dim,top⟩:=local_width_args a
  change c.indices 187500=m at w
  change c.indices 187515=n at dim
  change c.indices 31=a.indices 31 at top
  obtain ⟨co,gr,endptr,ix⟩:=arranged_side_banks side c
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ enter.1 enter.2.1 alloc.1,halted_sequence _ _ _ alloc.2.1,
    (ix _ (by decide) (by cases side <;>decide) (by cases side <;>decide) (by decide)).trans w,
    (ix _ (by decide) (by cases side <;>decide) (by cases side <;>decide) (by decide)).trans dim,
    (ix 191410 (by decide) (by cases side <;>decide) (by cases side <;>decide) (by decide)).trans mx,
    co.trans top,?_,?_,(run_memory _ _).trans (run_memory _ _),(run_reals _ _).trans (run_reals _ _),?_⟩
  · change f.indices (targetGramPort side)=_;simpa only [top,dim,w] using gr
  · change f.indices 31=_;simpa only [top,dim,w] using endptr
  · intro j keep c0 c1 range
    simp at keep
    apply (ix j (by tauto) c0 c1 (by omega)).trans
    change (run widthArgs a).indices j=a.indices j
    apply run_index_outside;simp [widthArgs,destination];omega
end NLARootBatch.LocalTarget
end
