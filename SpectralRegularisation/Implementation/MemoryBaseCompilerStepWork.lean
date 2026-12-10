module

public import SpectralRegularisation.Implementation.MemoryBaseCompilerProgramWork
public import SpectralRegularisation.Implementation.MemoryBaseCompilerStateWork

@[expose] public section

/-! Exact two-step simulation of each source opcode. Read/write addresses
are translated, all real values agree, and the prefix below B is retained. -/
noncomputable section
set_option autoImplicit false
namespace NLAMemoryBaseCompiler
open DeterministicSpectralRegularisation

theorem step_compile {base scratch B : ℕ} {p : Program}
    (hFresh : Fresh base scratch p) {logical physical logicalFinal : MachineState}
    (hRel : StateRel base scratch B logical physical)
    (instruction : Instruction) (hFetch : p[logical.pc]?=some instruction)
    (hStep : step p logical=some logicalFinal) :
    ∃ physicalFinal,execute (compile base scratch p) 2 physical=some physicalFinal ∧
      StateRel base scratch B logicalFinal physicalFinal ∧
      (∀ address,address<B → physicalFinal.memory address=physical.memory address) := by
  have hI:=hFresh.2 instruction (List.mem_of_getElem? hFetch)
  have h0:=compile_fetch base scratch p logical.pc 0 instruction hFetch (by decide)
  have h1:=compile_fetch base scratch p logical.pc 1 instruction hFetch (by decide)
  cases instruction with
  | literal dst q next =>
    simp only [block,Nat.add_zero,List.getElem?_cons_zero,List.getElem?_cons_succ] at h0 h1
    simp [step,hFetch] at hStep
    subst logicalFinal
    let prepared : MachineState:={physical with pc:=2*logical.pc+1,indices:=Function.update physical.indices scratch (0)}
    let final : MachineState:={prepared with pc:=2*next,registers:=Function.update prepared.registers dst ((q:ℝ))}
    have hCore : CoreRel base scratch B logical prepared := hRel.core.scratch_update hFresh.1 (0) (2*logical.pc+1)
    refine ⟨final,?_,(hCore.real_update dst next ((q:ℝ))).toState rfl,fun _ _=>rfl⟩
    simp [execute,step,hRel.pc,h0,h1,prepared,final,hRel.registers]
  | copy dst src next =>
    simp only [block,Nat.add_zero,List.getElem?_cons_zero,List.getElem?_cons_succ] at h0 h1
    simp [step,hFetch] at hStep
    subst logicalFinal
    let prepared : MachineState:={physical with pc:=2*logical.pc+1,indices:=Function.update physical.indices scratch (0)}
    let final : MachineState:={prepared with pc:=2*next,registers:=Function.update prepared.registers dst (logical.registers src)}
    have hCore : CoreRel base scratch B logical prepared := hRel.core.scratch_update hFresh.1 (0) (2*logical.pc+1)
    refine ⟨final,?_,(hCore.real_update dst next (logical.registers src)).toState rfl,fun _ _=>rfl⟩
    simp [execute,step,hRel.pc,h0,h1,prepared,final,hRel.registers]
  | add dst left right next =>
    simp only [block,Nat.add_zero,List.getElem?_cons_zero,List.getElem?_cons_succ] at h0 h1
    simp [step,hFetch] at hStep
    subst logicalFinal
    let prepared : MachineState:={physical with pc:=2*logical.pc+1,indices:=Function.update physical.indices scratch (0)}
    let final : MachineState:={prepared with pc:=2*next,registers:=Function.update prepared.registers dst (logical.registers left+logical.registers right)}
    have hCore : CoreRel base scratch B logical prepared := hRel.core.scratch_update hFresh.1 (0) (2*logical.pc+1)
    refine ⟨final,?_,(hCore.real_update dst next (logical.registers left+logical.registers right)).toState rfl,fun _ _=>rfl⟩
    simp [execute,step,hRel.pc,h0,h1,prepared,final,hRel.registers]
  | sub dst left right next =>
    simp only [block,Nat.add_zero,List.getElem?_cons_zero,List.getElem?_cons_succ] at h0 h1
    simp [step,hFetch] at hStep
    subst logicalFinal
    let prepared : MachineState:={physical with pc:=2*logical.pc+1,indices:=Function.update physical.indices scratch (0)}
    let final : MachineState:={prepared with pc:=2*next,registers:=Function.update prepared.registers dst (logical.registers left-logical.registers right)}
    have hCore : CoreRel base scratch B logical prepared := hRel.core.scratch_update hFresh.1 (0) (2*logical.pc+1)
    refine ⟨final,?_,(hCore.real_update dst next (logical.registers left-logical.registers right)).toState rfl,fun _ _=>rfl⟩
    simp [execute,step,hRel.pc,h0,h1,prepared,final,hRel.registers]
  | mul dst left right next =>
    simp only [block,Nat.add_zero,List.getElem?_cons_zero,List.getElem?_cons_succ] at h0 h1
    simp [step,hFetch] at hStep
    subst logicalFinal
    let prepared : MachineState:={physical with pc:=2*logical.pc+1,indices:=Function.update physical.indices scratch (0)}
    let final : MachineState:={prepared with pc:=2*next,registers:=Function.update prepared.registers dst (logical.registers left*logical.registers right)}
    have hCore : CoreRel base scratch B logical prepared := hRel.core.scratch_update hFresh.1 (0) (2*logical.pc+1)
    refine ⟨final,?_,(hCore.real_update dst next (logical.registers left*logical.registers right)).toState rfl,fun _ _=>rfl⟩
    simp [execute,step,hRel.pc,h0,h1,prepared,final,hRel.registers]
  | div dst numerator denominator next =>
    simp only [block,Nat.add_zero,List.getElem?_cons_zero,List.getElem?_cons_succ] at h0 h1
    by_cases hDen : logical.registers denominator=0
    · simp [step,hFetch,hDen] at hStep
    ·
      simp [step,hFetch,hDen] at hStep
      subst logicalFinal
      let prepared : MachineState:={physical with pc:=2*logical.pc+1,indices:=Function.update physical.indices scratch (0)}
      let final : MachineState:={prepared with pc:=2*next,registers:=Function.update prepared.registers dst (logical.registers numerator/logical.registers denominator)}
      have hCore : CoreRel base scratch B logical prepared := hRel.core.scratch_update hFresh.1 (0) (2*logical.pc+1)
      refine ⟨final,?_,(hCore.real_update dst next (logical.registers numerator/logical.registers denominator)).toState rfl,fun _ _=>rfl⟩
      simp [execute,step,hRel.pc,h0,h1,prepared,final,hRel.registers,hDen]
  | read dst address next =>
    simp only [block,Nat.add_zero,List.getElem?_cons_zero,List.getElem?_cons_succ] at h0 h1
    rcases hI with ⟨hSourceBase,hSourceScratch⟩
    simp [step,hFetch] at hStep
    subst logicalFinal
    let prepared : MachineState:={physical with pc:=2*logical.pc+1,indices:=Function.update physical.indices scratch (B+logical.indices address)}
    let final : MachineState:={prepared with pc:=2*next,registers:=Function.update prepared.registers dst (logical.memory (logical.indices address))}
    have hCore : CoreRel base scratch B logical prepared := hRel.core.scratch_update hFresh.1 (B+logical.indices address) (2*logical.pc+1)
    refine ⟨final,?_,(hCore.real_update dst next (logical.memory (logical.indices address))).toState rfl,fun _ _=>rfl⟩
    simp [execute,step,hRel.pc,h0,h1,prepared,final,hRel.registers,hSourceScratch,hRel.base_value,hRel.indices address hSourceBase hSourceScratch,hRel.memory]
  | indexToReal dst src next =>
    simp only [block,Nat.add_zero,List.getElem?_cons_zero,List.getElem?_cons_succ] at h0 h1
    rcases hI with ⟨hSourceBase,hSourceScratch⟩
    simp [step,hFetch] at hStep
    subst logicalFinal
    let prepared : MachineState:={physical with pc:=2*logical.pc+1,indices:=Function.update physical.indices scratch (0)}
    let final : MachineState:={prepared with pc:=2*next,registers:=Function.update prepared.registers dst ((logical.indices src:ℝ))}
    have hCore : CoreRel base scratch B logical prepared := hRel.core.scratch_update hFresh.1 (0) (2*logical.pc+1)
    refine ⟨final,?_,(hCore.real_update dst next ((logical.indices src:ℝ))).toState rfl,fun _ _=>rfl⟩
    simp [execute,step,hRel.pc,h0,h1,prepared,final,hRel.registers,hSourceScratch,hRel.base_value,hRel.indices src hSourceBase hSourceScratch]
  | indexLiteral dst value next =>
    simp only [block,Nat.add_zero,List.getElem?_cons_zero,List.getElem?_cons_succ] at h0 h1
    rcases hI with ⟨hDstBase,hDstScratch⟩
    simp [step,hFetch] at hStep
    subst logicalFinal
    let prepared : MachineState:={physical with pc:=2*logical.pc+1,indices:=Function.update physical.indices scratch 0}
    let final : MachineState:={prepared with pc:=2*next,indices:=Function.update prepared.indices dst (value)}
    have hCore : CoreRel base scratch B logical prepared := hRel.core.scratch_update hFresh.1 0 (2*logical.pc+1)
    refine ⟨final,?_,(hCore.index_update dst next (value) hDstBase hDstScratch).toState rfl,fun _ _=>rfl⟩
    simp [execute,step,hRel.pc,h0,h1,prepared,final]
  | indexAdd dst left right next =>
    simp only [block,Nat.add_zero,List.getElem?_cons_zero,List.getElem?_cons_succ] at h0 h1
    rcases hI with ⟨hDstBase,hDstScratch,hLeftBase,hLeftScratch,hRightBase,hRightScratch⟩
    simp [step,hFetch] at hStep
    subst logicalFinal
    let prepared : MachineState:={physical with pc:=2*logical.pc+1,indices:=Function.update physical.indices scratch 0}
    let final : MachineState:={prepared with pc:=2*next,indices:=Function.update prepared.indices dst (logical.indices left+logical.indices right)}
    have hCore : CoreRel base scratch B logical prepared := hRel.core.scratch_update hFresh.1 0 (2*logical.pc+1)
    refine ⟨final,?_,(hCore.index_update dst next (logical.indices left+logical.indices right) hDstBase hDstScratch).toState rfl,fun _ _=>rfl⟩
    simp [execute,step,hRel.pc,h0,h1,prepared,final,hLeftScratch,hRightScratch,hRel.indices left hLeftBase hLeftScratch,hRel.indices right hRightBase hRightScratch]
  | indexSub dst left right next =>
    simp only [block,Nat.add_zero,List.getElem?_cons_zero,List.getElem?_cons_succ] at h0 h1
    rcases hI with ⟨hDstBase,hDstScratch,hLeftBase,hLeftScratch,hRightBase,hRightScratch⟩
    simp [step,hFetch] at hStep
    subst logicalFinal
    let prepared : MachineState:={physical with pc:=2*logical.pc+1,indices:=Function.update physical.indices scratch 0}
    let final : MachineState:={prepared with pc:=2*next,indices:=Function.update prepared.indices dst (logical.indices left-logical.indices right)}
    have hCore : CoreRel base scratch B logical prepared := hRel.core.scratch_update hFresh.1 0 (2*logical.pc+1)
    refine ⟨final,?_,(hCore.index_update dst next (logical.indices left-logical.indices right) hDstBase hDstScratch).toState rfl,fun _ _=>rfl⟩
    simp [execute,step,hRel.pc,h0,h1,prepared,final,hLeftScratch,hRightScratch,hRel.indices left hLeftBase hLeftScratch,hRel.indices right hRightBase hRightScratch]
  | indexMul dst left right next =>
    simp only [block,Nat.add_zero,List.getElem?_cons_zero,List.getElem?_cons_succ] at h0 h1
    rcases hI with ⟨hDstBase,hDstScratch,hLeftBase,hLeftScratch,hRightBase,hRightScratch⟩
    simp [step,hFetch] at hStep
    subst logicalFinal
    let prepared : MachineState:={physical with pc:=2*logical.pc+1,indices:=Function.update physical.indices scratch 0}
    let final : MachineState:={prepared with pc:=2*next,indices:=Function.update prepared.indices dst (logical.indices left*logical.indices right)}
    have hCore : CoreRel base scratch B logical prepared := hRel.core.scratch_update hFresh.1 0 (2*logical.pc+1)
    refine ⟨final,?_,(hCore.index_update dst next (logical.indices left*logical.indices right) hDstBase hDstScratch).toState rfl,fun _ _=>rfl⟩
    simp [execute,step,hRel.pc,h0,h1,prepared,final,hLeftScratch,hRightScratch,hRel.indices left hLeftBase hLeftScratch,hRel.indices right hRightBase hRightScratch]
  | branchLT left right yes no =>
    simp only [block,Nat.add_zero,List.getElem?_cons_zero,List.getElem?_cons_succ] at h0 h1
    simp [step,hFetch] at hStep
    subst logicalFinal
    let next:=if logical.registers left<logical.registers right then yes else no
    let prepared : MachineState:={physical with pc:=2*logical.pc+1,indices:=Function.update physical.indices scratch 0}
    let final : MachineState:={prepared with pc:=2*next}
    have hCore : CoreRel base scratch B logical prepared := hRel.core.scratch_update hFresh.1 0 (2*logical.pc+1)
    refine ⟨final,?_,(hCore.pc_change next (2*next)).toState rfl,fun _ _=>rfl⟩
    simp [execute,step,hRel.pc,h0,h1,prepared,final,next,hRel.registers,mul_ite]
  | branchEQ left right yes no =>
    simp only [block,Nat.add_zero,List.getElem?_cons_zero,List.getElem?_cons_succ] at h0 h1
    simp [step,hFetch] at hStep
    subst logicalFinal
    let next:=if logical.registers left=logical.registers right then yes else no
    let prepared : MachineState:={physical with pc:=2*logical.pc+1,indices:=Function.update physical.indices scratch 0}
    let final : MachineState:={prepared with pc:=2*next}
    have hCore : CoreRel base scratch B logical prepared := hRel.core.scratch_update hFresh.1 0 (2*logical.pc+1)
    refine ⟨final,?_,(hCore.pc_change next (2*next)).toState rfl,fun _ _=>rfl⟩
    simp [execute,step,hRel.pc,h0,h1,prepared,final,next,hRel.registers,mul_ite]
  | indexBranchLT left right yes no =>
    simp only [block,Nat.add_zero,List.getElem?_cons_zero,List.getElem?_cons_succ] at h0 h1
    rcases hI with ⟨hLeftBase,hLeftScratch,hRightBase,hRightScratch⟩
    simp [step,hFetch] at hStep
    subst logicalFinal
    let next:=if logical.indices left<logical.indices right then yes else no
    let prepared : MachineState:={physical with pc:=2*logical.pc+1,indices:=Function.update physical.indices scratch 0}
    let final : MachineState:={prepared with pc:=2*next}
    have hCore : CoreRel base scratch B logical prepared := hRel.core.scratch_update hFresh.1 0 (2*logical.pc+1)
    refine ⟨final,?_,(hCore.pc_change next (2*next)).toState rfl,fun _ _=>rfl⟩
    simp [execute,step,hRel.pc,h0,h1,prepared,final,next,hRel.registers,mul_ite,hLeftScratch,hRightScratch,hRel.indices left hLeftBase hLeftScratch,hRel.indices right hRightBase hRightScratch]
  | write address src next =>
    simp only [block,Nat.add_zero,List.getElem?_cons_zero,List.getElem?_cons_succ] at h0 h1
    rcases hI with ⟨hSourceBase,hSourceScratch⟩
    simp [step,hFetch] at hStep
    subst logicalFinal
    let prepared : MachineState:=
      {physical with
        pc:=2*logical.pc+1
        indices:=Function.update physical.indices scratch (B+logical.indices address)}
    let final : MachineState:=
      {prepared with
        pc:=2*next
        memory:=Function.update physical.memory (B+logical.indices address) (logical.registers src)}
    have hCore : CoreRel base scratch B logical prepared :=
      hRel.core.scratch_update hFresh.1 (B+logical.indices address) (2*logical.pc+1)
    refine ⟨final,?_,(hCore.memory_update (logical.indices address) next (logical.registers src)).toState rfl,?_⟩
    · simp [execute,step,hRel.pc,h0,h1,prepared,final,hRel.registers,hRel.base_value,
        hSourceScratch,hRel.indices address hSourceBase hSourceScratch]
    · exact translated_write_prefix B (logical.indices address) (logical.registers src) physical.memory
  | halt =>
    simp [step,hFetch] at hStep

end NLAMemoryBaseCompiler
end
