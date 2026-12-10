module

public import SpectralRegularisation.Implementation.NaturalCeilLogWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Reuses the existing exact eight-instruction natural ceil-log kernel,
with attribution to NaturalCeilLogWork. All five caller index words are
cached and restored by charged ordinary code. This supplies the actual
power-of-two leaf count; no power, depth or table is a raw input. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreePower
open DeterministicSpectralRegularisation NLANaturalIndexCode

def prefixAssignments : List Assignment := [
  .literal 114386 0,.add 114390 100 114386,.add 114391 102 114386,
  .add 114392 103 114386,.add 114393 104 114386,.add 114394 105 114386,
  .add 105 114380 114386]

def returnAssignments : List Assignment := [
  .add 114382 100 114386,.add 114381 103 114386,
  .add 100 114390 114386,.add 102 114391 114386,.add 103 114392 114386,
  .add 104 114393 114386,.add 105 114394 114386]

def powerProgram : Program := embedProgram (code prefixAssignments 0)
  NLANaturalCeilLog.ceilLogProgram (code returnAssignments 15++[.halt]) (.copy 0 0 15)

theorem program_length : powerProgram.length=23 := by
  simp [powerProgram,embedProgram,code_length,prefixAssignments,returnAssignments,
    NLANaturalCeilLog.ceilLogProgram_length]

theorem setup_execute (s : MachineState) (hp : s.pc=0) :
    execute powerProgram 7 s=some (run prefixAssignments s) := by
  have h:=code_execute prefixAssignments []
    (NLANaturalCeilLog.ceilLogProgram.map (relocateInstruction 7 (.copy 0 0 15))++
      (code returnAssignments 15++[.halt])) s hp
  simpa only [powerProgram,embedProgram,code_length,prefixAssignments,List.length_cons,
    List.length_nil,List.nil_append,List.append_assoc] using h

theorem powerProgram_correct (n : ℕ) (s : MachineState) (hp : s.pc=0)
    (hn : s.indices 114380=n) :
    ∃ final,execute powerProgram (3*Nat.clog 2 n+20) s=some final ∧
      Halted powerProgram final ∧ final.pc=22 ∧
      final.indices 114382=Nat.clog 2 n ∧ final.indices 114381=2^(Nat.clog 2 n) ∧
      n ≤ final.indices 114381 ∧ 0<final.indices 114381 ∧
      final.indices 114381<2*max 1 n ∧
      final.memory=s.memory ∧ final.registers=s.registers ∧
      (∀ i,i<114380 ∨ 114400 ≤ i → final.indices i=s.indices i) := by
  let ready : MachineState:=run prefixAssignments s
  have hPc : ready.pc=(code prefixAssignments 0).length:=by
    simp [ready,run_pc,hp,code_length]
  have hN : ready.indices 105=n:=by
    simp [ready,prefixAssignments,run,applyAssignment,destination,value,hn]
  obtain ⟨mid,hCall,hFetch,hMidPc,hD,hP,hCover,hPos,hUpper,hLeast,hInput,hMem,hReal,hI⟩:=
    NLANaturalCeilLog.ceilLogProgram_in_caller (code prefixAssignments 0)
      (code returnAssignments 15++[.halt]) (.copy 0 0 15) n ready hPc hN
  change execute powerProgram (3*Nat.clog 2 n+5) ready=some mid at hCall
  have hZero : mid.indices 114386=0:=by
    rw [hI 114386 (by decide) (by decide) (by decide) (by decide)]
    simp [ready,prefixAssignments,run,applyAssignment,destination,value]
  have hCache (i j : ℕ) (hij : (i,j)∈[(114390,100),(114391,102),(114392,103),(114393,104),(114394,105)]) :
      mid.indices i=s.indices j:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hij
    rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals rw [hI _ (by decide) (by decide) (by decide) (by decide)]
    all_goals simp [ready,prefixAssignments,run,applyAssignment,destination,value]
  have hStop : execute powerProgram 1 mid=some {mid with pc:=15}:=by
    simp only [powerProgram] at hFetch ⊢
    simp [execute,step,hFetch]
  let before : Program:=(code prefixAssignments 0)++NLANaturalCeilLog.ceilLogProgram.map
    (relocateInstruction 7 (.copy 0 0 15))
  have hBefore : before.length=15:=by
    simp [before,code_length,prefixAssignments,NLANaturalCeilLog.ceilLogProgram_length]
  have hProgram : powerProgram=before++code returnAssignments before.length++[.halt]:=by
    simp [powerProgram,before,embedProgram,code_length,prefixAssignments,hBefore,NLANaturalCeilLog.ceilLogProgram_length,List.append_assoc]
  have hTail : execute powerProgram 7 {mid with pc:=15}=
      some (run returnAssignments {mid with pc:=15}):=by
    have h:=code_execute returnAssignments before [.halt] {mid with pc:=15} (by simpa only [hBefore])
    rw [←hProgram] at h
    exact h
  let final : MachineState:=run returnAssignments {mid with pc:=15}
  have hAll : execute powerProgram (7+(3*Nat.clog 2 n+5)+(1+7)) s=some final:=by
    rw [show 7+(3*Nat.clog 2 n+5)+(1+7)=7+((3*Nat.clog 2 n+5)+(1+7)) by omega,
      execute_add,setup_execute s hp,Option.bind_some]
    change execute powerProgram ((3*Nat.clog 2 n+5)+(1+7)) ready=some final
    rw [execute_add,hCall,Option.bind_some,execute_add,hStop,Option.bind_some]
    exact hTail
  have hDFinal : final.indices 114382=Nat.clog 2 n:=by
    simpa [final,returnAssignments,run,applyAssignment,destination,value,hZero] using hD
  have hPFinal : final.indices 114381=2^(Nat.clog 2 n):=by
    simpa [final,returnAssignments,run,applyAssignment,destination,value,hZero,hD] using hP
  have hFrame : ∀ i,i<114380 ∨ 114400 ≤ i → final.indices i=s.indices i:=by
    intro i hi
    by_cases h100 : i=100
    · subst i
      simpa [final,returnAssignments,run,applyAssignment,destination,value,hZero] using hCache 114390 100 (by simp)
    by_cases h102 : i=102
    · subst i
      simpa [final,returnAssignments,run,applyAssignment,destination,value,hZero] using hCache 114391 102 (by simp)
    by_cases h103 : i=103
    · subst i
      simpa [final,returnAssignments,run,applyAssignment,destination,value,hZero] using hCache 114392 103 (by simp)
    by_cases h104 : i=104
    · subst i
      simpa [final,returnAssignments,run,applyAssignment,destination,value,hZero] using hCache 114393 104 (by simp)
    by_cases h105 : i=105
    · subst i
      simpa [final,returnAssignments,run,applyAssignment,destination,value,hZero] using hCache 114394 105 (by simp)
    have hr : ∀ a∈returnAssignments,i≠destination a:=by
      intro a ha
      simp [returnAssignments] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [destination] <;> omega
    have hs : ∀ a∈prefixAssignments,i≠destination a:=by
      intro a ha
      simp [prefixAssignments] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [destination] <;> omega
    exact (run_index_outside returnAssignments {mid with pc:=15} i hr).trans
      ((hI i h100 h102 h103 h104).trans (run_index_outside prefixAssignments s i hs))
  have hPcFinal : final.pc=22:=by simp [final,run_pc,returnAssignments]
  have hHalt : Halted powerProgram final:=by
    simp [Halted,hPcFinal,powerProgram,embedProgram,code,prefixAssignments,returnAssignments,
      NLANaturalCeilLog.ceilLogProgram,relocateInstruction,instruction]
  refine ⟨final,?_,hHalt,hPcFinal,hDFinal,hPFinal,?_,?_,?_,?_,?_,hFrame⟩
  · simpa only [show 7+(3*Nat.clog 2 n+5)+(1+7)=3*Nat.clog 2 n+20 by omega] using hAll
  · rw [hPFinal];exact Nat.le_pow_clog (by decide : 1<(2:ℕ)) n
  · rw [hPFinal];positivity
  · simpa only [hPFinal,hP,hD] using hUpper
  · exact (run_memory returnAssignments _).trans (hMem.trans (run_memory prefixAssignments _))
  · exact (run_reals returnAssignments _).trans (hReal.trans (run_reals prefixAssignments _))

end NLAFastL1TreePower
end
