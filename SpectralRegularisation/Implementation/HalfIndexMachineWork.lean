module

public import SpectralRegularisation

@[expose] public section

/-! Fixed9-entry computation of floor(N/2) by ordinary index additions
and comparisons. Nat division appears only in the specification and proof.
No scratch promise, division opcode, field conversion or output oracle. -/
noncomputable section
set_option autoImplicit false
namespace NLAHalfIndexMachine
open DeterministicSpectralRegularisation

def halfProgram : Program := [
  .indexLiteral 1 0 1,.indexLiteral 2 0 2,.indexLiteral 3 1 3,.indexLiteral 4 2 4,
  .indexAdd 5 2 3 5,.indexBranchLT 5 0 6 8,
  .indexAdd 1 1 3 7,.indexAdd 2 2 4 4,.halt]

def readyState (s : MachineState) : MachineState :=
  {s with pc:=4,indices:=Function.update (Function.update
    (Function.update (Function.update s.indices 1 0) 2 0) 3 1) 4 2}

def advance (s : MachineState) : MachineState :=
  {s with pc:=4,indices:=Function.update (Function.update
    (Function.update s.indices 5 (s.indices 2+1)) 1 (s.indices 1+1)) 2 (s.indices 2+2)}

def stopped (s : MachineState) : MachineState :=
  {s with pc:=8,indices:=Function.update s.indices 5 (s.indices 2+1)}

theorem halfProgram_length : halfProgram.length=9 := rfl

theorem setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute halfProgram 4 s=some (readyState s) := by
  simp [execute,step,halfProgram,readyState,hpc]

theorem advance_execute (s : MachineState) (hpc : s.pc=4)
    (hOne : s.indices 3=1) (hTwo : s.indices 4=2)
    (h : s.indices 2+1<s.indices 0) :
    execute halfProgram 4 s=some (advance s) := by
  simp [execute,step,halfProgram,advance,hpc,hOne,hTwo,h]

theorem stopped_execute (s : MachineState) (hpc : s.pc=4)
    (hOne : s.indices 3=1) (h : ¬s.indices 2+1<s.indices 0) :
    execute halfProgram 2 s=some (stopped s) := by
  simp [execute,step,halfProgram,stopped,hpc,hOne,h]

theorem stopped_halted (s : MachineState) : Halted halfProgram (stopped s) := by
  simp [Halted,halfProgram,stopped]

theorem suffix_correct (n j : ℕ) (s : MachineState) (hpc : s.pc=4)
    (hN : s.indices 0=n) (hJ : s.indices 1=j) (hU : s.indices 2=2*j)
    (hBelow : 2*j≤n) (hOne : s.indices 3=1) (hTwo : s.indices 4=2) :
    ∃ ticks final, execute halfProgram ticks s=some final ∧ Halted halfProgram final ∧
      final.indices 1=n/2 ∧ final.indices 0=n ∧
      final.memory=s.memory ∧ final.registers=s.registers ∧
      (∀ i, 6 ≤ i → final.indices i=s.indices i) ∧ ticks≤4*(n/2-j)+2 := by
  by_cases h : 2*j+1<n
  · have he:=advance_execute s hpc hOne hTwo (by rw [hU,hN];exact h)
    obtain ⟨ticks,final,hr,hh,hHalf,hNF,hMem,hReal,hFrame,ht⟩:=
      suffix_correct n (j+1) (advance s) rfl
        (by simpa [advance] using hN) (by simp [advance,hJ])
        (by simp [advance,hU];omega) (by omega)
        (by simpa [advance] using hOne) (by simpa [advance] using hTwo)
    refine ⟨4+ticks,final,?_,hh,hHalf,hNF,hMem,hReal,?_,?_⟩
    · rw [execute_add,he,Option.bind_some]
      exact hr
    · intro i hi
      rw [hFrame i hi]
      have h1 : i≠1:=by omega
      have h2 : i≠2:=by omega
      have h5 : i≠5:=by omega
      change Function.update (Function.update (Function.update s.indices 5 (s.indices 2+1))
        1 (s.indices 1+1)) 2 (s.indices 2+2) i=_
      rw [Function.update_of_ne h2,Function.update_of_ne h1,Function.update_of_ne h5]
    · omega
  · have hEq : n/2=j:=by omega
    refine ⟨2,stopped s,stopped_execute s hpc hOne (by rw [hU,hN];exact h),
      stopped_halted s,?_,?_,rfl,rfl,?_,by omega⟩
    · simpa [stopped] using hJ.trans hEq.symm
    · simpa [stopped] using hN
    · intro i hi
      exact Function.update_of_ne (by omega : i≠5) _ _
termination_by n-2*j
decreasing_by omega

theorem halfProgram_correct (n : ℕ) (s : MachineState) (hpc : s.pc=0) (hN : s.indices 0=n) :
    ∃ ticks final, execute halfProgram ticks s=some final ∧ Halted halfProgram final ∧
      final.indices 1=n/2 ∧ final.indices 0=n ∧
      final.memory=s.memory ∧ final.registers=s.registers ∧
      (∀ i, 6 ≤ i → final.indices i=s.indices i) ∧ ticks≤2*n+6 := by
  obtain ⟨ticks,final,he,hh,hHalf,hNF,hMem,hReal,hFrame,ht⟩:=
    suffix_correct n 0 (readyState s) rfl (by simpa [readyState] using hN)
      (by simp [readyState]) (by simp [readyState]) (by omega)
      (by simp [readyState]) (by simp [readyState])
  refine ⟨4+ticks,final,?_,hh,hHalf,hNF,hMem,hReal,?_,by omega⟩
  · rw [execute_add,setup_execute s hpc,Option.bind_some]
    exact he
  · intro i hi
    rw [hFrame i hi]
    have h1 : i≠1:=by omega
    have h2 : i≠2:=by omega
    have h3 : i≠3:=by omega
    have h4 : i≠4:=by omega
    change Function.update (Function.update (Function.update (Function.update s.indices 1 0)
      2 0) 3 1) 4 2 i=_
    rw [Function.update_of_ne h4,Function.update_of_ne h3,Function.update_of_ne h2,Function.update_of_ne h1]

theorem half_in_caller (before after : Program) (stop : Instruction)
    (n : ℕ) (s : MachineState) (hpc : s.pc=before.length) (hN : s.indices 0=n) :
    ∃ ticks final, execute (embedProgram before halfProgram after stop) ticks s=some final ∧
      (embedProgram before halfProgram after stop)[final.pc]?=some stop ∧
      final.indices 1=n/2 ∧ final.indices 0=n ∧ final.memory=s.memory ∧ final.registers=s.registers ∧
      (∀ i, 6 ≤ i → final.indices i=s.indices i) ∧ ticks≤2*n+6 := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨ticks,result,he,hh,hHalf,hNF,hMem,hReal,hFrame,ht⟩:=halfProgram_correct n initial rfl hN
  have hStart : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hTrace:=embedProgram_execute before halfProgram after stop ticks initial result he
  rw [hStart] at hTrace
  exact ⟨ticks,relocateState before.length result,hTrace,
    embedProgram_halt_target before halfProgram after stop result hh,hHalf,hNF,hMem,hReal,hFrame,ht⟩

end NLAHalfIndexMachine
end
