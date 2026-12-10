module

/- A charged ordinary-memory update p -> p+1. Only its first real word is
   changed; the coefficient buffer and all indices remain ordinary data. -/
public import SpectralRegularisation.Implementation.PolynomialLogProgramWork

@[expose] public section

noncomputable section
namespace NLAPolynomialConstantIncrement
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial

def incrementProgram : Program := [
  .read 0 15 1,.literal 1 1 2,.add 0 0 1 3,.write 15 0 4,.halt]

def result (s : MachineState) : MachineState :=
  {s with
    pc := 4
    registers := Function.update (Function.update s.registers 0 (s.memory (s.indices 15)+1)) 1 1
    memory := Function.update s.memory (s.indices 15) (s.memory (s.indices 15)+1)}

theorem incrementProgram_length : incrementProgram.length=5 := rfl

theorem result_execute (s : MachineState) (hpc : s.pc=0) :
    execute incrementProgram 4 s=some (result s) := by
  simp [execute,step,incrementProgram,hpc,result]
  funext r
  by_cases h0 : r=0 <;> by_cases h1 : r=1 <;> simp_all

theorem incrementProgram_correct (P base : ℕ) (hP : 0<P) (p : Polynomial ℂ)
    (s : MachineState) (hpc : s.pc=0) (hBase : s.indices 15=base)
    (hWords : ∀ i<P, readComplex s.memory base i=p.coeff i) :
    ∃ final, execute incrementProgram 4 s=some final ∧ Halted incrementProgram final ∧ final.pc=4 ∧
      (∀ i<P, readComplex final.memory base i=(p+1).coeff i) ∧
      (∀ z, z≠base → final.memory z=s.memory z) ∧ final.indices=s.indices ∧
      (∀ r, 2≤r → final.registers r=s.registers r) := by
  refine ⟨result s,result_execute s hpc,rfl,rfl,?_,?_,rfl,?_⟩
  · intro i hi
    by_cases hZero : i=0
    · subst i
      have hRe := congrArg Complex.re (hWords 0 hP)
      have hIm := congrArg Complex.im (hWords 0 hP)
      change s.memory base=(p.coeff 0).re at hRe
      change s.memory (base+1)=(p.coeff 0).im at hIm
      apply Complex.ext <;> simp [result,hBase,readComplex,coeff_add,coeff_one,hRe,hIm]
    · have hUnchanged : readComplex (result s).memory base i=readComplex s.memory base i := by
        apply Complex.ext <;> simp [result,hBase,readComplex,
          Function.update_of_ne (by omega : base+2*i≠base),
          Function.update_of_ne (by omega : base+2*i+1≠base)]
      rw [hUnchanged,hWords i hi,coeff_add,coeff_one,ite_eq_right hZero,add_zero]
  · intro z hz
    simp [result,hBase,Function.update_of_ne hz]
  · intro r hr
    simp [result,Function.update_of_ne (by omega : r≠0),Function.update_of_ne (by omega : r≠1)]

theorem incrementProgram_in_caller (before after : Program) (stop : Instruction)
    (P base : ℕ) (hP : 0<P) (p : Polynomial ℂ)
    (s : MachineState) (hpc : s.pc=before.length) (hBase : s.indices 15=base)
    (hWords : ∀ i<P, readComplex s.memory base i=p.coeff i) :
    ∃ final, execute (embedProgram before incrementProgram after stop) 4 s=some final ∧
      (embedProgram before incrementProgram after stop)[final.pc]?=some stop ∧ final.pc=before.length+4 ∧
      (∀ i<P, readComplex final.memory base i=(p+1).coeff i) ∧
      (∀ z, z≠base → final.memory z=s.memory z) ∧ final.indices=s.indices ∧
      (∀ r, 2≤r → final.registers r=s.registers r) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨final,he,hh,hp,hw,hm,hi,hr⟩ := incrementProgram_correct P base hP p initial rfl hBase hWords
  have hStart : relocateState before.length initial=s := by
    change {s with pc := before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before incrementProgram after stop 4 initial final he
  rw [hStart] at hTrace
  exact ⟨relocateState before.length final,hTrace,embedProgram_halt_target before incrementProgram after stop final hh,
    congrArg (before.length+·) hp,hw,hm,hi,hr⟩

end NLAPolynomialConstantIncrement
