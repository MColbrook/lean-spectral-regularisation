module

public import SpectralRegularisation.Implementation.ComplexScalarInverseWork

@[expose] public section

noncomputable section
namespace NLANodewiseQuotient
open DeterministicSpectralRegularisation

def complexWord (memory : ℕ → ℝ) (base : ℕ) : ℂ := ⟨memory base,memory (base+1)⟩

/-- Actual stored numerator divided by the difference of two actual stored nodes.
All six input words are read before either output word is written. -/
def quotientProgram : Program := [
  .indexLiteral 1 1 1,
  .read 0 15 2,.indexAdd 3 15 1 3,.read 1 3 4,
  .read 2 16 5,.indexAdd 3 16 1 6,.read 3 3 7,
  .read 4 17 8,.indexAdd 3 17 1 9,.read 5 3 10,
  .sub 2 2 4 11,.sub 3 3 5 12,
  .mul 6 2 2 13,.mul 9 3 3 14,.add 6 6 9 15,
  .mul 7 0 2 16,.mul 9 1 3 17,.add 7 7 9 18,.div 7 7 6 19,
  .mul 8 1 2 20,.mul 9 0 3 21,.sub 8 8 9 22,.div 8 8 6 23,
  .write 18 7 24,.indexAdd 3 18 1 25,.write 3 8 26,.halt]

theorem quotientProgram_length : quotientProgram.length = 27 := rfl

def loaded (s : MachineState) : MachineState :=
  let z := complexWord s.memory (s.indices 15)
  let a := complexWord s.memory (s.indices 16)
  let b := complexWord s.memory (s.indices 17)
  {s with
    pc := 10
    indices := Function.update (Function.update s.indices 1 1) 3 (s.indices 17+1)
    registers := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.registers 0 z.re) 1 z.im) 2 a.re) 3 a.im) 4 b.re) 5 b.im}

theorem loaded_execute (s : MachineState) (hpc : s.pc = 0) :
    execute quotientProgram 10 s = some (loaded s) := by
  simp [execute,step,quotientProgram,hpc,loaded,complexWord]

def difference (s : MachineState) : MachineState :=
  {s with pc := 12,registers := Function.update (Function.update s.registers 2
    (s.registers 2-s.registers 4)) 3 (s.registers 3-s.registers 5)}

theorem difference_execute (s : MachineState) (hpc : s.pc = 10) :
    execute quotientProgram 2 s = some (difference s) := by
  simp [execute,step,quotientProgram,hpc,difference]

def divided (s : MachineState) : MachineState :=
  let d := s.registers 2*s.registers 2+s.registers 3*s.registers 3
  let re := (s.registers 0*s.registers 2+s.registers 1*s.registers 3)/d
  let im := (s.registers 1*s.registers 2-s.registers 0*s.registers 3)/d
  {s with pc := 23,registers := Function.update (Function.update (Function.update
    (Function.update s.registers 6 d) 7 re) 8 im) 9 (s.registers 0*s.registers 3)}

theorem divided_execute (s : MachineState) (hpc : s.pc = 12)
    (hd : s.registers 2*s.registers 2+s.registers 3*s.registers 3 ≠ 0) :
    execute quotientProgram 11 s = some (divided s) := by
  simp [execute,step,quotientProgram,hpc,divided,hd]
  funext i
  by_cases h6 : i = 6 <;> by_cases h7 : i = 7 <;>
    by_cases h8 : i = 8 <;> by_cases h9 : i = 9 <;> simp_all

def stored (s : MachineState) : MachineState :=
  {s with
    pc := 26
    indices := Function.update s.indices 3 (s.indices 18+1)
    memory := Function.update (Function.update s.memory (s.indices 18) (s.registers 7))
      (s.indices 18+1) (s.registers 8)}

theorem stored_execute (s : MachineState) (hpc : s.pc = 23) (hOne : s.indices 1 = 1) :
    execute quotientProgram 3 s = some (stored s) := by
  simp [execute,step,quotientProgram,hpc,hOne,stored]

def result (s : MachineState) : MachineState := stored (divided (difference (loaded s)))

theorem result_execute (s : MachineState) (hpc : s.pc = 0)
    (hApart : complexWord s.memory (s.indices 16) ≠ complexWord s.memory (s.indices 17)) :
    execute quotientProgram 26 s = some (result s) := by
  have hd := NLAComplexScalarInverse.denominator_ne_zero
    (complexWord s.memory (s.indices 16)-complexWord s.memory (s.indices 17))
    (sub_ne_zero.mpr hApart)
  have heDiv := divided_execute (difference (loaded s)) rfl (by
    simpa [difference,loaded,Complex.sub_re,Complex.sub_im] using hd)
  have heStore := stored_execute (divided (difference (loaded s))) rfl (by simp [divided,difference,loaded])
  rw [show 26 = 10+(2+(11+3)) by decide,execute_add,loaded_execute s hpc,Option.bind_some,
    execute_add,difference_execute (loaded s) rfl,Option.bind_some,
    execute_add,heDiv,Option.bind_some]
  exact heStore

/-- Exact complex division, ordinary memory and alias-safe input loading.
No inverse, difference, denominator, product, or execution witness is supplied. -/
theorem quotientProgram_correct (s : MachineState) (hpc : s.pc = 0)
    (hApart : complexWord s.memory (s.indices 16) ≠ complexWord s.memory (s.indices 17)) :
    ∃ final, execute quotientProgram 26 s = some final ∧ Halted quotientProgram final ∧
      final.pc = 26 ∧ complexWord final.memory (s.indices 18) =
        complexWord s.memory (s.indices 15) /
          (complexWord s.memory (s.indices 16)-complexWord s.memory (s.indices 17)) ∧
      (∀ a, a ≠ s.indices 18 → a ≠ s.indices 18+1 → final.memory a = s.memory a) ∧
      (∀ i, i ≠ 1 → i ≠ 3 → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  refine ⟨result s,result_execute s hpc hApart,rfl,rfl,?_,?_,?_,?_⟩
  · apply Complex.ext <;>
      simp [result,stored,divided,difference,loaded,complexWord,Complex.div_re,
        Complex.div_im,Complex.normSq_apply,add_div,sub_div]
  · intro a h0 h1
    simp [result,stored,divided,difference,loaded,Function.update_of_ne h0,Function.update_of_ne h1]
  · intro i h1 h3
    simp [result,stored,divided,difference,loaded,h1,h3]
  · intro i hi
    simp [result,stored,divided,difference,loaded,
      Function.update_of_ne (by omega : i ≠ 0),Function.update_of_ne (by omega : i ≠ 1),
      Function.update_of_ne (by omega : i ≠ 2),Function.update_of_ne (by omega : i ≠ 3),
      Function.update_of_ne (by omega : i ≠ 4),Function.update_of_ne (by omega : i ≠ 5),
      Function.update_of_ne (by omega : i ≠ 6),Function.update_of_ne (by omega : i ≠ 7),
      Function.update_of_ne (by omega : i ≠ 8),Function.update_of_ne (by omega : i ≠ 9)]

theorem quotientProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc = before.length)
    (hApart : complexWord s.memory (s.indices 16) ≠ complexWord s.memory (s.indices 17)) :
    ∃ final, execute (embedProgram before quotientProgram after stop) 26 s = some final ∧
      (embedProgram before quotientProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+26 ∧ complexWord final.memory (s.indices 18) =
        complexWord s.memory (s.indices 15) /
          (complexWord s.memory (s.indices 16)-complexWord s.memory (s.indices 17)) ∧
      (∀ a, a ≠ s.indices 18 → a ≠ s.indices 18+1 → final.memory a = s.memory a) ∧
      (∀ i, i ≠ 1 → i ≠ 3 → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  let source : MachineState := {s with pc := 0}
  obtain ⟨final,he,hh,hp,hw,hm,hi,hr⟩ := quotientProgram_correct source rfl hApart
  have hStart : relocateState before.length source = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,←hpc]
  have ht := embedProgram_execute before quotientProgram after stop 26 source final he
  rw [hStart] at ht
  exact ⟨relocateState before.length final,ht,
    embedProgram_halt_target before quotientProgram after stop final hh,
    congrArg (before.length+·) hp,hw,hm,hi,hr⟩

end NLANodewiseQuotient

