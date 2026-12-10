module

public import SpectralRegularisation.Implementation.FastL1TopTwoQueryFramesWork

@[expose] public section

/-! The actual cell query returns the value of `without first second q`.
Combined with the reused BestTwo.without_minimum result, this is the
minimum of the represented set after excluding the original query label. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TopTwoQueryCorrect
open DeterministicSpectralRegularisation NLAFastL1TopTwo NLAFastL1TopTwoCellData
  NLAFastL1TopTwoQueryMachine NLAFastL1TopTwoQueryRuntime NLAFastL1TopTwoQueryFrames

def Value (s : MachineState) (f : ℕ → ℝ) : Option ℕ → Prop
  | none => s.registers 10=0
  | some i => s.registers 10=1 ∧ s.registers 11=f i

theorem output_value (s : MachineState) (base : ℕ) (f : ℕ → ℝ) (q : ℕ)
    (first second : Option ℕ) (hB : s.indices 114410=base)
    (hQ : s.registers 7=(q:ℝ)) (hData : Cell s.memory base f first second) :
    Value (queryOutput s) f (without first second q) := by
  have hC:=context_values s
  have hSecondMemory : (secondContext s).memory=s.memory:=rfl
  cases first with
  | none =>
    have hF : s.memory (base+3)=0:=hData.1
    have h0 : ¬(flagState s).registers 8<(flagState s).registers 0:=by
      rw [hC.1,hC.2.1,hB,hF];simp
    simp [queryOutput,h0,without,Value,emptyValue]
  | some i =>
    have hF : s.memory (base+3)=1 ∧ s.memory (base+4)=f i ∧ s.memory (base+5)=(i:ℝ):=by
      simpa only [Entry,Nat.add_assoc] using hData.1
    have h0 : (flagState s).registers 8<(flagState s).registers 0:=by
      rw [hC.1,hC.2.1,hB,hF.1];norm_num
    have hFirstLabel : (firstContext s).registers 2=(i:ℝ):=by
      rw [hC.2.2.2.1,hB];exact hF.2.2
    have hQuery : (firstContext s).registers 7=(q:ℝ):=hC.2.2.2.2.1.trans hQ
    by_cases hSame : i=q
    · have hEq : (firstContext s).registers 7=(firstContext s).registers 2:=by
        rw [hFirstLabel,hQuery,hSame]
      cases second with
      | none =>
        have hS : s.memory (base+6)=0:=hData.2
        have h2 : ¬(secondContext s).registers 8<(secondContext s).registers 3:=by
          rw [hC.2.2.2.2.2.1,hC.2.2.2.2.2.2.1,hB,hS];simp
        simp [queryOutput,h0,hEq,h2,without,hSame,Value,emptyValue]
      | some k =>
        have hS : s.memory (base+6)=1 ∧ s.memory (base+7)=f k ∧ s.memory (base+8)=(k:ℝ):=by
          simpa only [Entry,Nat.add_assoc] using hData.2
        have h2 : (secondContext s).registers 8<(secondContext s).registers 3:=by
          rw [hC.2.2.2.2.2.1,hC.2.2.2.2.2.2.1,hB,hS.1];norm_num
        have hAddress : (secondContext s).indices 114424=base+6:=hC.2.2.2.2.2.2.2.trans (by rw [hB])
        simpa [queryOutput,h0,hEq,h2,without,hSame,Value,secondValue,hAddress,hSecondMemory,Nat.add_assoc] using hS.2.1
    · have hEq : (firstContext s).registers 7≠(firstContext s).registers 2:=by
        rw [hFirstLabel,hQuery]
        exact_mod_cast Ne.symm hSame
      have hValue : (firstContext s).registers 1=f i:=by
        rw [hC.2.2.1,hB];exact hF.2.1
      simp [queryOutput,h0,hEq,without,hSame,Value,firstValue,hValue]

theorem queryProgram_correct (s : MachineState) (hp : s.pc=0) (base : ℕ)
    (f : ℕ → ℝ) (q : ℕ) (first second : Option ℕ) (hB : s.indices 114410=base)
    (hQ : s.registers 7=(q:ℝ)) (hData : Cell s.memory base f first second) :
    ∃ ticks final,execute queryProgram ticks s=some final ∧ Halted queryProgram final ∧
      Value final f (without first second q) ∧ final.memory=s.memory ∧
      (∀ i,i<114421 ∨ 114429 ≤ i → final.indices i=s.indices i) ∧
      (∀ i,12 ≤ i → final.registers i=s.registers i) ∧ ticks ≤ 18 := by
  obtain ⟨t,he,hh,ht⟩:=query_execute s hp
  have hFrame:=execution_frames s (queryOutput s) t he
  exact ⟨t,queryOutput s,he,hh,output_value s base f q first second hB hQ hData,
    output_memory s,hFrame.1,hFrame.2,ht⟩

end NLAFastL1TopTwoQueryCorrect
end
