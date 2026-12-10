module

public import SpectralRegularisation.Implementation.ToomStridedGatherWork
public import SpectralRegularisation.Implementation.ToomDFSControllerWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductCopyOrSame
open DeterministicSpectralRegularisation

def guard : Instruction := .indexBranchLT 17 16 1 20
def code : Program := embedProgram [guard] NLAToomStridedGather.gatherProgram [.halt] (.copy 0 0 20)
def finished (s : MachineState) : MachineState :=
 NLAToomDFSController.jumpState (relocateState 1 s) 20

theorem finished_memory (s : MachineState) : (finished s).memory=s.memory := rfl

theorem code_length : code.length=21 := by decide

theorem final_halted (s : MachineState) (hp : s.pc=20) : Halted code s := by
 change code[s.pc]?=some .halt
 rw [hp]
 rfl

theorem guard_fetched : code[0]?=some guard := rfl

theorem code_correct (count source destination : ℕ) (s : MachineState) (hp : s.pc=0)
    (hc : s.indices 0=count) (hs : s.indices 16=source) (hd : s.indices 17=destination)
    (hstride : s.indices 20=1) (hsep : source=destination ∨ destination+2*count ≤ source) :
    ∃ticks final,execute code ticks s=some final ∧ Halted code final ∧ final.pc=20 ∧
      (∀i,i<count → NLAToomStridedGather.complexWord final.memory destination i=
        NLAToomStridedGather.complexWord s.memory source i) ∧
      (∀x,x<destination ∨ destination+2*count ≤ x → final.memory x=s.memory x) ∧
      final.indices 0=count ∧ (∀i,7 ≤ i → final.indices i=s.indices i) ∧
      (∀i,1 ≤ i → final.registers i=s.registers i) ∧ ticks ≤ 11*count+10 := by
 have hfetch : code[s.pc]?=some guard := by rw [hp];exact guard_fetched
 by_cases hlt : destination<source
 · have hseparate : destination+2*count ≤ source := by
    rcases hsep with heq|hsep
    · omega
    · exact hsep
   obtain ⟨ticks,z,he,hh,_hzpc,hv,hf,hzero,hi,hr,ht⟩:=
    NLAToomStridedGather.gatherProgram_correct count source destination 1 {s with pc:=0}
      rfl hc hs hd hstride (by omega) (Or.inl hseparate)
   let branch : MachineState:={s with pc:=1}
   have hBranch : execute code 1 s=some branch := by
    simp [execute,step,hfetch,guard,hd,hs,hlt,branch]
   have hStart : relocateState [guard].length {s with pc:=0}=branch := by
    rfl
   have hEmbedded:=embedProgram_execute [guard] NLAToomStridedGather.gatherProgram [.halt]
    (.copy 0 0 20) ticks {s with pc:=0} z he
   rw [hStart] at hEmbedded
   have hTarget:=embedProgram_halt_target [guard] NLAToomStridedGather.gatherProgram [.halt]
    (.copy 0 0 20) z hh
   have hJump:=NLAToomDFSController.copy_self_execute code (relocateState 1 z) 20 hTarget
   refine ⟨1+ticks+1,finished z,?_,final_halted _ rfl,rfl,?_,hf,hzero,hi,hr,?_⟩
   · rw [execute_add,execute_add,hBranch,Option.bind_some]
     change (execute code ticks branch).bind _=_
     rw [show execute code ticks branch=some (relocateState 1 z) from hEmbedded,Option.bind_some]
     exact hJump
   · intro i hii
     rw [finished_memory]
     simpa only [Nat.one_mul] using hv i hii
   · omega
 · have heq : source=destination := by
    rcases hsep with heq|hsep
    · exact heq
    · omega
   let final : MachineState:={s with pc:=20}
   have hRun : execute code 1 s=some final := by
    simp [execute,step,hfetch,guard,hd,hs,hlt,final]
   refine ⟨1,final,hRun,final_halted _ rfl,rfl,?_,?_,hc,?_,?_,?_⟩
   · intro i _hi
     rw [heq]
   · intro x _hx
     rfl
   · intro i _hi
     rfl
   · intro i _hi
     rfl
   · omega

end NLAQuotientProductCopyOrSame
