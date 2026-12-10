module

public import SpectralRegularisation.Implementation.BrentKungPowerTableExecutionWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerTableCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABrentKungPowerTableProgram NLABrentKungPowerTableData NLABrentKungPowerTableExecution

theorem powerTableProgram_length (radix : ℕ) :
    (powerTableProgram radix).length=address radix 9+1 := by
  rw [root_split radix 9 (by decide)]
  have hAfter : afterBlocks radix 9=[] := rfl
  rw [hAfter,List.append_nil,List.length_append,beforeBlocks_length radix 9 (by decide)]
  rfl

theorem powerTableProgram_in_caller (before after : Program) (stop : Instruction)
    (radix e steps sbase mbase table B : ℕ)
    (hk : 2≤radix) (he : 0<e) (hTable : table+tableWords e steps≤B)
    (hSource : sbase+2*e≤B) (hModulus : mbase+2*(e+1)≤B)
    (hSourceSep : sbase+2*e≤table ∨ table+tableWords e steps≤sbase)
    (hModulusSep : mbase+2*(e+1)≤table ∨ table+tableWords e steps≤mbase)
    (p M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (hp : p.degree<(e : WithBot ℕ)) (s : MachineState) (hpc : s.pc=before.length)
    (hInput : Inputs e steps sbase mbase table B s)
    (hSourceWords : ∀ i<e,readComplex s.memory sbase i=p.coeff i)
    (hModulusWords : ∀ i<e+1,readComplex s.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (embedProgram before (powerTableProgram radix) after stop) ticks s=some final ∧
      (embedProgram before (powerTableProgram radix) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address radix 9 ∧ ticks≤tableClock radix e steps ∧
      final.indices 0=e ∧ final.indices 1=steps+1 ∧ final.indices 16=table ∧
      final.indices 17=rowBase e table steps ∧
      final.indices 2740=NLABrentKungModularProductProgram.workspaceEnd radix e B ∧
      (∀ r<steps+1,∀ i<e,readComplex final.memory (rowBase e table r) i=
        (NLABrentKungPowerTableAlgebra.powerResidue M p r).coeff i) ∧
      (∀ i<e,readComplex final.memory sbase i=p.coeff i) ∧
      (∀ i<e+1,readComplex final.memory mbase i=M.coeff i) ∧
      (∀ x,(x<table ∨ table+tableWords e steps≤x) →
        (x<B ∨ NLABrentKungModularProductProgram.workspaceEnd radix e B≤x) →
        final.memory x=s.memory x) ∧
      (∀ r,2760≤r → final.indices r=s.indices r) ∧
      (∀ r,32≤r → final.registers r=s.registers r) := by
  let start : MachineState := {s with pc := 0}
  have hStartInputs : Inputs e steps sbase mbase table B start :=
    inputs_of_high_frame _ _ _ _ _ _ s start hInput (fun _ _ => rfl)
  obtain ⟨ticks,result,hRun,hHalt,hPc,hClock,hCount,hRows,hBase,hLast,hEnd,hWords,
      hInputWords,hMSource,hMemory,hIndices,hRegisters⟩ :=
    powerTableProgram_correct radix e steps sbase mbase table B hk he hTable hSource hModulus
      hSourceSep hModulusSep p M hM hDegree hp start rfl hStartInputs hSourceWords hModulusWords
  have hStart : relocateState before.length start=s := by
    change {s with pc := before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hCall := embedProgram_execute before (powerTableProgram radix) after stop ticks start result hRun
  rw [hStart] at hCall
  exact ⟨ticks,relocateState before.length result,hCall,
    embedProgram_halt_target before (powerTableProgram radix) after stop result hHalt,
    congrArg (before.length+·) hPc,hClock,hCount,hRows,hBase,hLast,hEnd,hWords,
    hInputWords,hMSource,hMemory,hIndices,hRegisters⟩

end NLABrentKungPowerTableCaller
