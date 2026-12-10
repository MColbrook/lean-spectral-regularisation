module

public import SpectralRegularisation.Implementation.FastL1PhaseRootWork
public import SpectralRegularisation.Implementation.FastL1SeedRootWork
public import SpectralRegularisation.Implementation.FastL1TreePowerWork

@[expose] public section

/-! Whole physical phases, attained initialization and computed tree
power in arbitrary fixed caller contexts. These ordinary relocation
bridges retain the original kernel-checked clocks and frames. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RawComponentCaller
open DeterministicSpectralRegularisation NLAFastL1PhaseData NLAFastL1GeneratedPointMath
  NLAFastL1SweepCandidates NLAFastL1SweepOutputMath

theorem power_in_caller (before after : Program) (stop : Instruction) (n : ℕ)
    (s : MachineState) (hp : s.pc=before.length) (hN : s.indices 114380=n) :
    ∃ final,execute (embedProgram before NLAFastL1TreePower.powerProgram after stop) (3*Nat.clog 2 n+20) s=some final ∧
      (embedProgram before NLAFastL1TreePower.powerProgram after stop)[final.pc]?=some stop ∧
      final.indices 114382=Nat.clog 2 n ∧ final.indices 114381=2^(Nat.clog 2 n) ∧
      n ≤ final.indices 114381 ∧ 0<final.indices 114381 ∧ final.indices 114381<2*max 1 n ∧
      final.memory=s.memory ∧ final.registers=s.registers ∧
      (∀ r,r<114380 ∨ 114400 ≤ r → final.indices r=s.indices r) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨result,he,hh,hPC,hD,hP,hCover,hPositive,hUpper,hMemory,hRegisters,hI⟩:=
    NLAFastL1TreePower.powerProgram_correct n initial rfl hN
  have hStart : relocateState before.length initial=s:=by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hExec:=embedProgram_execute before NLAFastL1TreePower.powerProgram after stop (3*Nat.clog 2 n+20) initial result he
  rw [hStart] at hExec
  exact ⟨relocateState before.length result,hExec,
    embedProgram_halt_target before NLAFastL1TreePower.powerProgram after stop result hh,
    hD,hP,hCover,hPositive,hUpper,hMemory,hRegisters,hI⟩

theorem seed_in_caller (before after : Program) (stop : Instruction) (n source output : ℕ)
    (s : MachineState) (hp : s.pc=before.length) (hn : 2 ≤ n)
    (hN : s.indices 114379=n) (hSource : s.indices 114001=source) (hOutput : s.indices 114300=output)
    (hSep : output+n ≤ source ∨ source+2*n ≤ output) :
    ∃ ticks final,execute (embedProgram before NLAFastL1SeedMachine.seedProgram after stop) ticks s=some final ∧
      (embedProgram before NLAFastL1SeedMachine.seedProgram after stop)[final.pc]?=some stop ∧
      (∀ q,q<n → final.memory (output+q)=NLAFastL1SeedData.seed s.memory source q) ∧
      (∀ q,q<n → ∃ j,j<n ∧ j≠q ∧ final.memory (output+q)=NLAFastL1Nearest.distance s.memory source q j) ∧
      (∀ a,a<output ∨ output+n ≤ a → final.memory a=s.memory a) ∧
      (∀ r,r<114820 ∨ 114828 ≤ r → final.indices r=s.indices r) ∧
      (∀ r,9 ≤ r → final.registers r=s.registers r) ∧ ticks ≤ 20*n+8 := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨t,result,he,hh,hSeed,hAttained,hOutside,hI,hR,ht⟩:=
    NLAFastL1SeedRoot.seedProgram_correct n source output initial rfl hn hN hSource hOutput hSep
  have hStart : relocateState before.length initial=s:=by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hExec:=embedProgram_execute before NLAFastL1SeedMachine.seedProgram after stop t initial result he
  rw [hStart] at hExec
  exact ⟨t,relocateState before.length result,hExec,
    embedProgram_halt_target before NLAFastL1SeedMachine.seedProgram after stop result hh,
    hSeed,hAttained,hOutside,hI,hR,ht⟩

theorem phase_in_caller (before after : Program) (stop : Instruction) (a b : Bool)
    (n source output D : ℕ) (original : ℕ → ℝ) (s : MachineState) (hp : s.pc=before.length)
    (hParams : Params n source output D s) (hSize : n ≤ 2^D) (hPower : 2^D ≤ 2*n)
    (hSpan : source+2*n ≤ output) (hWords : ∀ i,i<2*n → s.memory (source+i)=original (source+i)) :
    ∃ ticks final,execute (embedProgram before (NLAFastL1PhaseProgram.phaseProgram a b) after stop) ticks s=some final ∧
      (embedProgram before (NLAFastL1PhaseProgram.phaseProgram a b) after stop)[final.pc]?=some stop ∧
      (∀ q,q<n → Result (score original source (reflectionSign a) (reflectionSign b))
        (fun j=>s.memory (output+j)) (candidates n source original (reflectionSign a) (reflectionSign b))
        q (final.memory (output+q))) ∧
      (∀ x,x<output ∨ output+128*n ≤ x → final.memory x=s.memory x) ∧
      (∀ r,KeptIndex r → final.indices r=s.indices r) ∧
      (∀ r,24 ≤ r → final.registers r=s.registers r) ∧
      ticks ≤ 224*n*D+14*D+168*n+100*2^D+121 ∧ ticks ≤ 1000*(n+1)*(D+1) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨t,result,he,hh,hResults,hOutside,hI,hR,hExact,hTime⟩:=
    NLAFastL1PhaseRoot.phaseProgram_correct a b n source output D original initial rfl {hParams with}
      hSize hPower hSpan hWords
  have hStart : relocateState before.length initial=s:=by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hExec:=embedProgram_execute before (NLAFastL1PhaseProgram.phaseProgram a b) after stop t initial result he
  rw [hStart] at hExec
  exact ⟨t,relocateState before.length result,hExec,
    embedProgram_halt_target before (NLAFastL1PhaseProgram.phaseProgram a b) after stop result hh,
    hResults,hOutside,hI,hR,hExact,hTime⟩

end NLAFastL1RawComponentCaller
end
