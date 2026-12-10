module

public import SpectralRegularisation.LiteralInputCopy

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace NLALiteralInputCopy
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLANaturalIndexCode

private theorem earlier_halt {p : Program} {s f g : MachineState} {a b : ℕ}
    (ea : execute p a s=some f) (ha : Halted p f) (eb : execute p b s=some g) (hle : a≤b) : b=a := by
  rw [show b=a+(b-a) by omega,execute_add,ea,Option.bind_some] at eb
  change p[f.pc]?=some .halt at ha
  have hs : step p f=none := by simp [step,ha]
  cases d : b-a with
  | zero => omega
  | succ k =>
    simp only [d,execute,hs,Option.bind_none] at eb
    cases eb

/-- The existing original-input copy finishes in at most six instructions
per input word plus seventeen setup and transfer instructions. The same
computed state satisfies the published copy contract. -/
theorem copied_input_with_clock (n : ℕ) (A : CMatrix n) (delta : ℝ) :
    let s:=initialState n A delta
    ∃ ticks t,execute copyInputProgram ticks s=some t ∧ Halted copyInputProgram t ∧
      ticks ≤ 6*length n+17 ∧ t.indices 0=length n ∧ t.indices 30=n ∧
      (∀ i,t.indices (i+32)=s.indices i) ∧ (∀ i,t.registers (i+32)=s.registers i) ∧
      (∀ i,t.memory (length n+i)=s.memory i) ∧ (∀ i,i<length n → t.memory i=s.memory i) := by
  let s:=initialState n A delta
  let prep:=run assignments s
  have start:=program_correct assignments s rfl
  have args : prep.indices 0=length n ∧ prep.indices 15=0 ∧ prep.indices 16=length n := by
    simp [prep,assignments,run,applyAssignment,destination,value,Function.update,s,initialState,length,Nat.mul_comm]
  obtain ⟨t,f,ec,hc,_,_,_,_,bound⟩:=
    copyWordsProgram_correct (length n) 0 (length n) {prep with pc:=0} rfl args.1 args.2.1 args.2.2
      (Or.inr (by omega))
  let total:=assignments.length+1+(t+1+0)
  have trace : ChainExecution kernels s total f :=
    .cons _ _ _ prep f _ _ start.1 start.2.1 (.cons _ [] prep f f t 0 ec hc (.nil f))
  have he:=NLARootChargedChainEndpoint.chain_executes kernels endPc (by simp [kernels]) s f total rfl trace
  have hb : total≤6*length n+17 := by
    have nlen : assignments.length=9 := by decide
    dsimp only [total];omega
  obtain ⟨u,out,eu,hu,data⟩:=copied_input n A delta
  have equal : u=total := by
    cases Nat.le_total u total with
    | inl h => exact (earlier_halt eu hu he h).symm
    | inr h => exact earlier_halt he (input_copy_halt _ rfl) eu h
  exact ⟨u,out,eu,hu,equal ▸ hb,data⟩

end NLALiteralInputCopy
end
