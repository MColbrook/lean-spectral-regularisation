module

public import SpectralRegularisation.Implementation.PolynomialTransformScalarWriterWork
public import SpectralRegularisation.Implementation.ResultantScalarFactorMachineWork

@[expose] public section

/-! Actual constant-pair Euclidean transform leaf. The scalar inputs are the
actual leading words returned by the prior ordinary coefficient scan. -/

noncomputable section
set_option maxRecDepth 16384
namespace NLAPolynomialConstantTransformMachine

open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
open NLAPolynomialHalfGcdAlgebra
open NLAPolynomialTransformScalarWriter (writerProgram TransformWords)
open NLAResultantScalarFactorMachine (factorProgram word)

def prefixCode : Program := [
  .copy 24 20 1,.copy 25 21 2,.copy 20 22 3,.copy 21 23 4,
  .copy 22 24 5,.copy 23 25 6,.indexLiteral 1130 1 7,.indexLiteral 1131 1 8]
def writeStop : Instruction := .literal 0 0 136
def writeBridge : Program := [
  .literal 1 0 137,.literal 2 1 138,.literal 3 0 139,.literal 4 1 140,
  .literal 5 0 141,.copy 6 28 142,.copy 7 29 143]
def beforeWriter : Program := embedProgram prefixCode factorProgram writeBridge writeStop
def afterFactor : Program := writeBridge++writerProgram.map (relocateInstruction 143 .halt)
def constantProgram : Program := embedProgram beforeWriter writerProgram [] .halt

def factorReady (s : MachineState) : MachineState :=
  let re := Function.update s.registers 24 (s.registers 20)
  let re := Function.update re 25 (s.registers 21)
  let re := Function.update re 20 (s.registers 22)
  let re := Function.update re 21 (s.registers 23)
  let re := Function.update re 22 (s.registers 20)
  let re := Function.update re 23 (s.registers 21)
  {s with pc := 8,registers := re,indices := Function.update (Function.update s.indices 1130 1) 1131 1}

def writerReady (s : MachineState) : MachineState :=
  let re := Function.update s.registers 0 0
  let re := Function.update re 1 0
  let re := Function.update re 2 1
  let re := Function.update re 3 0
  let re := Function.update re 4 1
  let re := Function.update re 5 0
  let re := Function.update re 6 (s.registers 28)
  {s with pc := 143,registers := Function.update re 7 (s.registers 29)}

theorem prefixCode_length : prefixCode.length = 8 := rfl

theorem beforeWriter_length : beforeWriter.length = 143 := by
  simp [beforeWriter,embedProgram,prefixCode_length,NLAResultantScalarFactorMachine.factorProgram_length,writeBridge]

theorem constantProgram_length : constantProgram.length = 163 := by
  simp [constantProgram,embedProgram,beforeWriter_length,NLAPolynomialTransformScalarWriter.writerProgram_length]

theorem constantProgram_as_factor : constantProgram = embedProgram prefixCode factorProgram afterFactor writeStop := by
  simp [constantProgram,beforeWriter,embedProgram,afterFactor,prefixCode_length,writeBridge,
    NLAResultantScalarFactorMachine.factorProgram_length,List.append_assoc]

theorem factorReady_execute (s : MachineState) (hpc : s.pc = 0) :
    execute constantProgram 8 s = some (factorReady s) := by
  rw [constantProgram_as_factor]
  simp [execute,DeterministicSpectralRegularisation.step,embedProgram,prefixCode,factorReady,hpc]

theorem writeBridge_instruction (i : ℕ) (hi : i < 7) : constantProgram[136+i]? = writeBridge[i]? := by
  rw [constantProgram_as_factor]
  have h := NLAResultantScalarFactorMachine.getElem_middle
    (prefixCode++factorProgram.map (relocateInstruction 8 writeStop)) writeBridge
    (writerProgram.map (relocateInstruction 143 .halt)) i (by simpa [writeBridge] using hi)
  simpa [embedProgram,afterFactor,prefixCode_length,NLAResultantScalarFactorMachine.factorProgram_length,
    List.append_assoc] using h

theorem writerReady_execute (s : MachineState) (hFetch : constantProgram[s.pc]? = some writeStop) :
    execute constantProgram 8 s = some (writerReady s) := by
  have h0 := writeBridge_instruction 0 (by decide)
  have h1 := writeBridge_instruction 1 (by decide)
  have h2 := writeBridge_instruction 2 (by decide)
  have h3 := writeBridge_instruction 3 (by decide)
  have h4 := writeBridge_instruction 4 (by decide)
  have h5 := writeBridge_instruction 5 (by decide)
  have h6 := writeBridge_instruction 6 (by decide)
  simp [execute,DeterministicSpectralRegularisation.step,hFetch,writeStop,h0,h1,h2,h3,h4,h5,h6,writeBridge,writerReady]

theorem constantProgram_correct (initial : MachineState) (hpc : initial.pc = 0)
    (hNonzero : word initial 22 23 ≠ 0) :
    ∃ ticks final, execute constantProgram ticks initial = some final ∧ Halted constantProgram final ∧
      final.pc = 162 ∧ ticks ≤ 168 ∧
      TransformWords final.memory (initial.indices 1400) 1
        (step (Polynomial.C (word initial 20 21/word initial 22 23))) ∧
      (∀ x, x < initial.indices 1400 ∨ initial.indices 1400+8 ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 5 ≤ i → i ≠ 1120 → i ≠ 1130 → i ≠ 1131 → i ≠ 1132 → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) := by
  obtain ⟨tf,v,ef,sf,pcF,ratio,memF,ixF,regF,costF⟩ :=
    NLAResultantScalarFactorMachine.factorProgram_in_caller prefixCode afterFactor writeStop
      1 1 (factorReady initial) (by simp [factorReady,prefixCode_length])
      (by simp [factorReady]) (by simp [factorReady]) (by simpa [factorReady,word] using hNonzero)
  rw [←constantProgram_as_factor] at ef sf
  have ratio' : word v 28 29 = -(word initial 20 21/word initial 22 23) := by
    simpa [factorReady,word,neg_div] using ratio
  have base : v.indices 1400 = initial.indices 1400 := by
    simpa [factorReady] using ixF 1400 (by decide) (by decide) (by decide)
  obtain ⟨final,ew,sw,pcW,regW,cellsW,memW,ixW⟩ :=
    NLAPolynomialTransformScalarWriter.writerProgram_in_caller beforeWriter [] .halt
      (writerReady v) (by simp [writerReady,beforeWriter_length])
  change execute constantProgram 19 (writerReady v) = some final at ew
  change Halted constantProgram final at sw
  have ec := factorReady_execute initial hpc
  have eb := writerReady_execute v sf
  have e0 := NLAScalarTrialSelector.execute_trans _ 8 tf initial _ v ec ef
  have e1 := NLAScalarTrialSelector.execute_trans _ (8+tf) 8 initial v _ e0 eb
  have e2 := NLAScalarTrialSelector.execute_trans _ (8+tf+8) 19 initial _ final e1 ew
  have cells (j : ℕ) (hj : j < 8) : final.memory (initial.indices 1400+j) = (writerReady v).registers j := by
    simpa [writerReady,base] using cellsW j hj
  refine ⟨8+tf+8+19,final,e2,sw,?_,?_,?_,?_,?_,?_⟩
  · simpa [beforeWriter_length] using pcW
  · have hc : Nat.clog 2 2 = 1 := by decide
    change tf ≤ 22*(Nat.clog 2 2+Nat.clog 2 2+Nat.clog 2 2)+67 at costF
    rw [hc] at costF
    omega
  · refine ⟨?_,?_,?_,?_⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      subst i
      apply Complex.ext
      · simpa [readComplex,NLAPolynomialHalfGcdAlgebra.step,writerReady] using cells 0 (by decide)
      · simpa [readComplex,NLAPolynomialHalfGcdAlgebra.step,writerReady] using cells 1 (by decide)
    · intro i hi
      have hi0 : i = 0 := by omega
      subst i
      apply Complex.ext
      · simpa [readComplex,NLAPolynomialHalfGcdAlgebra.step,writerReady] using cells 2 (by decide)
      · simpa [readComplex,NLAPolynomialHalfGcdAlgebra.step,writerReady,Nat.add_assoc] using cells 3 (by decide)
    · intro i hi
      have hi0 : i = 0 := by omega
      subst i
      apply Complex.ext
      · simpa [readComplex,NLAPolynomialHalfGcdAlgebra.step,writerReady] using cells 4 (by decide)
      · simpa [readComplex,NLAPolynomialHalfGcdAlgebra.step,writerReady,Nat.add_assoc] using cells 5 (by decide)
    · intro i hi
      have hi0 : i = 0 := by omega
      subst i
      apply Complex.ext
      · have h := (cells 6 (by decide)).trans (congrArg Complex.re ratio')
        simpa [readComplex,NLAPolynomialHalfGcdAlgebra.step,writerReady,word] using h
      · have h := (cells 7 (by decide)).trans (congrArg Complex.im ratio')
        simpa [readComplex,NLAPolynomialHalfGcdAlgebra.step,writerReady,word,Nat.add_assoc] using h
  · intro x hx
    exact (memW x (by simpa [writerReady,base] using hx)).trans (congrFun memF x)
  · intro i hi hi1120 hi1130 hi1131 hi1132
    rw [ixW i (by omega) (by omega) (by omega)]
    change v.indices i = initial.indices i
    simpa [factorReady,Function.update_of_ne hi1130,Function.update_of_ne hi1131] using ixF i hi hi1120 hi1132
  · intro i hi
    rw [congrFun regW i]
    simp only [writerReady,Function.update_of_ne (by omega : i ≠ 0),Function.update_of_ne (by omega : i ≠ 1),
      Function.update_of_ne (by omega : i ≠ 2),Function.update_of_ne (by omega : i ≠ 3),
      Function.update_of_ne (by omega : i ≠ 4),Function.update_of_ne (by omega : i ≠ 5),
      Function.update_of_ne (by omega : i ≠ 6),Function.update_of_ne (by omega : i ≠ 7)]
    simpa [factorReady,Function.update_of_ne (by omega : i ≠ 20),Function.update_of_ne (by omega : i ≠ 21),
      Function.update_of_ne (by omega : i ≠ 22),Function.update_of_ne (by omega : i ≠ 23),
      Function.update_of_ne (by omega : i ≠ 24),Function.update_of_ne (by omega : i ≠ 25)] using
      regF i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem constantProgram_in_caller (before after : Program) (stop : Instruction)
    (initial : MachineState) (hpc : initial.pc = before.length) (hNonzero : word initial 22 23 ≠ 0) :
    ∃ ticks final, execute (embedProgram before constantProgram after stop) ticks initial = some final ∧
      (embedProgram before constantProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+162 ∧ ticks ≤ 168 ∧
      TransformWords final.memory (initial.indices 1400) 1
        (step (Polynomial.C (word initial 20 21/word initial 22 23))) ∧
      (∀ x, x < initial.indices 1400 ∨ initial.indices 1400+8 ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 5 ≤ i → i ≠ 1120 → i ≠ 1130 → i ≠ 1131 → i ≠ 1132 → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hCost,hWords,hMem,hIx,hReal⟩ :=
    constantProgram_correct {initial with pc := 0} rfl hNonzero
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before constantProgram after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before constantProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hCost,hWords,hMem,hIx,hReal⟩

theorem constantProgram_for_polynomials (f g : Polynomial ℂ) (hf : f.natDegree = 0)
    (hg : g.natDegree = 0) (hNonzero : g ≠ 0) (initial : MachineState) (hpc : initial.pc = 0)
    (hF : word initial 20 21 = f.leadingCoeff) (hG : word initial 22 23 = g.leadingCoeff) :
    ∃ ticks final, execute constantProgram ticks initial = some final ∧ Halted constantProgram final ∧
      final.pc = 162 ∧ ticks ≤ 168 ∧ TransformWords final.memory (initial.indices 1400) 1 (step (f/g)) ∧
      (∀ x, x < initial.indices 1400 ∨ initial.indices 1400+8 ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 5 ≤ i → i ≠ 1120 → i ≠ 1130 → i ≠ 1131 → i ≠ 1132 → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) := by
  have constantLeading (p : Polynomial ℂ) (hp : p.natDegree = 0) : p = C p.leadingCoeff := by
    have hc : p.coeff 0 = p.leadingCoeff := by simpa [hp] using (coeff_natDegree (p := p))
    exact (NLAPolynomialResultantEuclid.constant_of_natDegree_zero p hp).trans (congrArg C hc)
  have quotient : f/g = C (word initial 20 21/word initial 22 23) := by
    rw [constantLeading f hf,constantLeading g hg,←C_div,←hF,←hG]
  obtain ⟨ticks,final,hRun,hStop,hPc,hCost,hWords,hMem,hIx,hReal⟩ :=
    constantProgram_correct initial hpc (by rw [hG];exact leadingCoeff_ne_zero.mpr hNonzero)
  rw [←quotient] at hWords
  exact ⟨ticks,final,hRun,hStop,hPc,hCost,hWords,hMem,hIx,hReal⟩

end NLAPolynomialConstantTransformMachine
end

