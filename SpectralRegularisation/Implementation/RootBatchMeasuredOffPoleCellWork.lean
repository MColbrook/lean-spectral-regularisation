module

public import SpectralRegularisation.Implementation.RootBatchMixedTargetOffPoleWork
public import SpectralRegularisation.Implementation.NodewiseQuotientWork

@[expose] public section

/-! Combine four signed real product cells and divide by the difference
of the two stored nodes using the existing exact nodewise quotient. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient

def fourWord (s : MachineState) (k : ℕ) : ℝ := s.memory (s.indices (131610+k))
def numeratorWord (s : MachineState) : ℂ := ⟨fourWord s 0-fourWord s 1,fourWord s 2+fourWord s 3⟩
def combineProducts : Program := [.read 0 131610 1,.read 1 131611 2,.read 2 131612 3,.read 3 131613 4,
  .sub 4 0 1 5,.add 5 2 3 6,.write 15 4 7,.indexLiteral 131615 1 8,.indexAdd 131614 15 131615 9,
  .write 131614 5 10,.halt]
def fourLoaded (s : MachineState) : MachineState :=
  {s with pc:=4,registers:=Function.update (Function.update (Function.update (Function.update s.registers
      0 (fourWord s 0)) 1 (fourWord s 1)) 2 (fourWord s 2)) 3 (fourWord s 3)}
def combined (s : MachineState) : MachineState :=
  {fourLoaded s with
    pc:=10
    registers:=Function.update (Function.update (fourLoaded s).registers 4 (numeratorWord s).re) 5 (numeratorWord s).im
    indices:=Function.update (Function.update s.indices 131615 1) 131614 (s.indices 15+1)
    memory:=Function.update (Function.update s.memory (s.indices 15) (numeratorWord s).re) (s.indices 15+1) (numeratorWord s).im}

theorem combine_words (s : MachineState) (pc : s.pc=0) :
    execute combineProducts 10 s=some (combined s) ∧ Halted combineProducts (combined s) ∧
    complexWord (combined s).memory (s.indices 15)=numeratorWord s ∧
    (∀ k,k < s.indices 15 ∨ s.indices 15+2≤k → (combined s).memory k=s.memory k) := by
  have enter : execute combineProducts 4 s=some (fourLoaded s):=by simp [execute,step,combineProducts,pc,fourLoaded,fourWord]
  have out : execute combineProducts 6 (fourLoaded s)=some (combined s):=by
    simp [execute,step,combineProducts,combined,fourLoaded,numeratorWord]
  refine ⟨by rw [show 10=4+6 by decide,execute_add,enter,Option.bind_some];exact out,rfl,?_,?_⟩
  · apply Complex.ext <;> simp [complexWord,combined]
  · intro k h
    simp [combined,Function.update_of_ne (by omega : k≠s.indices 15+1),Function.update_of_ne (by omega : k≠s.indices 15)]

def measuredOffPoleCell := sequenceProgram combineProducts quotientProgram

theorem off_pole_cell (s : MachineState) (pc : s.pc=0) (z pole : ℂ)
    (zw : complexWord s.memory (s.indices 16)=z) (pw : complexWord s.memory (s.indices 17)=pole)
    (zspan : s.indices 16+2≤s.indices 15) (pspan : s.indices 17+2≤s.indices 15) (apart : z≠pole) :
    ∃ f,execute measuredOffPoleCell 37 s=some f ∧ Halted measuredOffPoleCell f ∧
      complexWord f.memory (s.indices 18)=numeratorWord s/(z-pole) ∧
      (∀ x,x<s.indices 15 → x<s.indices 18 → f.memory x=s.memory x) := by
  obtain ⟨ex,hh,value,frame⟩:=combine_words s pc
  let b:={combined s with pc:=0}
  have keep (i : ℕ) (bound : i+2≤s.indices 15) : complexWord b.memory i=complexWord s.memory i:=by
    apply Complex.ext
    · exact frame i (Or.inl (by omega))
    · exact frame (i+1) (Or.inl (by omega))
  have i15 : b.indices 15=s.indices 15:=by simp [b,combined]
  have i16 : b.indices 16=s.indices 16:=by simp [b,combined]
  have i17 : b.indices 17=s.indices 17:=by simp [b,combined]
  have i18 : b.indices 18=s.indices 18:=by simp [b,combined]
  have rz : complexWord b.memory (b.indices 16)=z:=by rw [i16];exact (keep _ zspan).trans zw
  have rp : complexWord b.memory (b.indices 17)=pole:=by rw [i17];exact (keep _ pspan).trans pw
  obtain ⟨f,run,h,_,data,unchanged,_,_⟩:=quotientProgram_correct b rfl (by rw [rz,rp];exact apart)
  rw [i18,i15,rz,rp] at data
  rw [show complexWord b.memory (s.indices 15)=numeratorWord s from value] at data
  exact ⟨_,execute_sequence _ _ _ _ _ _ _ ex hh run,halted_sequence _ _ _ h,data,
    fun x hx hy=>(unchanged x (by rw [i18];omega) (by rw [i18];omega)).trans (frame x (Or.inl hx))⟩
end NLARootBatch.Packed
end
