module

public import SpectralRegularisation.Implementation.StructuredInversePaddingTraceWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInversePaddingRoot
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLAStructuredInversePaddingProgram NLAStructuredInversePaddingTrace

theorem paddingProgram_length : paddingProgram.length=programSize sources+1 := by
  simp [paddingProgram,chainCode_length,programSize]

theorem paddingProgram_correct (n N w a u v nodes base : ℕ) (hN : n ≤ N) (s : MachineState)
    (hpc : s.pc=0) (h : Inputs n N w a u v nodes base s)
    (hASeparate : a+2*n*n ≤ base) (hUSeparate : u+2*n*w ≤ base)
    (hVSeparate : v+2*w*n ≤ base) (hNodeSeparate : nodes+2*n ≤ base) :
    ∃ ticks final, execute paddingProgram ticks s=some final ∧ Halted paddingProgram final ∧
      final.pc=programSize sources ∧ ticks ≤ clock n N w ∧
      Caches n N w a u v nodes base final ∧
      Prepared n N w a u v nodes base hN s.memory final.memory ∧
      (∀ x, x<base ∨ finish n N w v base ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 6800 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨ticks,result,hTrace,ht,hCaches,hPrepared,hm,hi,hr⟩ :=
    padding_trace n N w a u v nodes base hN s h hASeparate hUSeparate hVSeparate hNodeSeparate
  have hNonempty : sources≠[] := by simp [sources]
  have he := chainExecution_compile hTrace [] [.halt] (programSize sources)
  simp only [List.nil_append,List.length_nil,ite_eq_right hNonempty] at he
  have hStart : {s with pc:=0}=s := by rw [←hpc]
  rw [hStart] at he
  let final : MachineState := {result with pc:=programSize sources}
  have hFinalCaches : Caches n N w a u v nodes base final :=
    NLAStructuredInversePaddingSetup.Caches.transfer n N w a u v nodes base hCaches (by intro i hi;rfl)
  refine ⟨ticks,final,he,?_,rfl,ht,hFinalCaches,hPrepared,hm,hi,hr⟩
  change paddingProgram[programSize sources]?=some .halt
  rw [paddingProgram,List.getElem?_append_right (by simp [chainCode_length,programSize])]
  simp [chainCode_length,programSize]

theorem paddingProgram_in_caller (before after : Program) (stop : Instruction)
    (n N w a u v nodes base : ℕ) (hN : n ≤ N) (s : MachineState)
    (hpc : s.pc=before.length) (h : Inputs n N w a u v nodes base s)
    (hASeparate : a+2*n*n ≤ base) (hUSeparate : u+2*n*w ≤ base)
    (hVSeparate : v+2*w*n ≤ base) (hNodeSeparate : nodes+2*n ≤ base) :
    ∃ ticks final, execute (embedProgram before paddingProgram after stop) ticks s=some final ∧
      (embedProgram before paddingProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+programSize sources ∧ ticks ≤ clock n N w ∧
      Caches n N w a u v nodes base final ∧
      Prepared n N w a u v nodes base hN s.memory final.memory ∧
      (∀ x, x<base ∨ finish n N w v base ≤ x → final.memory x=s.memory x) ∧
      (∀ i, 6800 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  let input : MachineState := {s with pc:=0}
  have hInput : Inputs n N w a u v nodes base input :=
    ⟨h.old_order,h.new_order,h.width,h.a_eq,h.u_eq,h.v_eq,h.nodes_eq,h.base_eq⟩
  obtain ⟨ticks,result,he,hh,hp,ht,hCaches,hPrepared,hm,hi,hr⟩ :=
    paddingProgram_correct n N w a u v nodes base hN input rfl hInput
      hASeparate hUSeparate hVSeparate hNodeSeparate
  have hStart : relocateState before.length input=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have heCaller := embedProgram_execute before paddingProgram after stop ticks input result he
  rw [hStart] at heCaller
  have hFinalCaches : Caches n N w a u v nodes base (relocateState before.length result) :=
    NLAStructuredInversePaddingSetup.Caches.transfer n N w a u v nodes base hCaches (by intro i hi;rfl)
  exact ⟨ticks,relocateState before.length result,heCaller,
    embedProgram_halt_target before paddingProgram after stop result hh,
    congrArg (before.length+·) hp,ht,hFinalCaches,hPrepared,hm,hi,hr⟩

end NLAStructuredInversePaddingRoot
