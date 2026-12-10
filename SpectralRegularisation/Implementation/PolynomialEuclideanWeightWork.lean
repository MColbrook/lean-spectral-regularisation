module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdBranchWork

@[expose] public section

/-! Actual normalized scalar-weight update and determinant-parity toggle
for the Euclidean step between the two HGCD recursive calls. -/

noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialEuclideanWeight

open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAResultantScalarFactorMachine (word)

def leadingProgram : Program := [.copy 20 36 1,.copy 21 37 2,.copy 22 38 3,.copy 23 39 4,.halt]
def leadingResult (s : MachineState) : MachineState :=
  let re := Function.update s.registers 20 (s.registers 36)
  let re := Function.update re 21 (s.registers 37)
  let re := Function.update re 22 (s.registers 38)
  {s with pc := 4,registers := Function.update re 23 (s.registers 39)}

def multiplyProgram : Program := [
  .mul 0 32 28 1,.mul 1 33 29 2,.sub 4 0 1 3,
  .mul 0 32 29 4,.mul 1 33 28 5,.add 33 0 1 6,.copy 32 4 7,.halt]
def multiplyResult (s : MachineState) : MachineState :=
  let re := Function.update s.registers 0 (s.registers 32*s.registers 28)
  let re := Function.update re 1 (s.registers 33*s.registers 29)
  let re := Function.update re 4 (s.registers 32*s.registers 28-s.registers 33*s.registers 29)
  let re := Function.update re 0 (s.registers 32*s.registers 29)
  let re := Function.update re 1 (s.registers 33*s.registers 28)
  let re := Function.update re 33 (s.registers 32*s.registers 29+s.registers 33*s.registers 28)
  {s with pc := 7,registers := Function.update re 32 (s.registers 32*s.registers 28-s.registers 33*s.registers 29)}

def toggleAssignments : List Assignment := [.literal 1541 1,.sub 1516 1541 1621]
def weightProgram : Program := sequence leadingProgram
  (sequence NLAResultantScalarFactorMachine.factorProgram (sequence multiplyProgram (program toggleAssignments)))

theorem leadingProgram_correct (s : MachineState) (hpc : s.pc = 0) :
    execute leadingProgram 4 s = some (leadingResult s) ∧ Halted leadingProgram (leadingResult s) := by
  constructor
  · simp [execute,step,leadingProgram,leadingResult,hpc]
  · rfl

theorem leadingResult_values (s : MachineState) :
    word (leadingResult s) 20 21 = word s 36 37 ∧ word (leadingResult s) 22 23 = word s 38 39 := by
  simp [word,leadingResult]

theorem leadingResult_frame (s : MachineState) (i : ℕ) (hi : 24 ≤ i) :
    (leadingResult s).registers i = s.registers i := by
  simp [leadingResult,Function.update_of_ne (by omega : i ≠ 20),Function.update_of_ne (by omega : i ≠ 21),
    Function.update_of_ne (by omega : i ≠ 22),Function.update_of_ne (by omega : i ≠ 23)]

theorem multiplyProgram_correct (s : MachineState) (hpc : s.pc = 0) :
    execute multiplyProgram 7 s = some (multiplyResult s) ∧ Halted multiplyProgram (multiplyResult s) := by
  constructor
  · simp [execute,step,multiplyProgram,multiplyResult,hpc]
  · rfl

theorem multiplyResult_value (s : MachineState) :
    word (multiplyResult s) 32 33 = word s 32 33*word s 28 29 := by
  apply Complex.ext <;> simp [word,multiplyResult,Complex.mul_re,Complex.mul_im]

theorem multiplyResult_frame (s : MachineState) (i : ℕ) (hi : 12 ≤ i) (h32 : i ≠ 32) (h33 : i ≠ 33) :
    (multiplyResult s).registers i = s.registers i := by
  simp [multiplyResult,Function.update_of_ne h32,Function.update_of_ne h33,
    Function.update_of_ne (by omega : i ≠ 0),Function.update_of_ne (by omega : i ≠ 1),
    Function.update_of_ne (by omega : i ≠ 4)]

theorem toggleAssignments_value (s : MachineState) :
    (run toggleAssignments s).indices 1516 = 1-s.indices 1621 := by
  simp [run,applyAssignment,value,destination,toggleAssignments]

theorem toggleAssignments_frame (s : MachineState) (i : ℕ) (h16 : i ≠ 1516) (h41 : i ≠ 1541) :
    (run toggleAssignments s).indices i = s.indices i := by
  apply run_index_outside
  simpa [toggleAssignments,destination] using And.intro h41 h16

theorem toggled_parity (p : ℕ) (hp : p ≤ 1) :
    1-p ≤ 1 ∧ (-1 : ℂ)^(1-p) = -((-1 : ℂ)^p) := by
  interval_cases p <;> norm_num

theorem weightProgram_length : weightProgram.length = 144 := by
  simp [weightProgram,NLAPolynomialFirstReturn.sequence_length,leadingProgram,multiplyProgram,
    program_length,toggleAssignments,NLAResultantScalarFactorMachine.factorProgram_length]

theorem weightProgram_correct (n m parity : ℕ) (hp : parity ≤ 1) (initial : MachineState)
    (hpc : initial.pc = 0) (hN : initial.indices 1130 = n) (hM : initial.indices 1131 = m)
    (hParity : initial.indices 1621 = parity) (hAlpha : word initial 36 37 ≠ 0) :
    ∃ ticks final, execute weightProgram ticks initial = some final ∧ Halted weightProgram final ∧ final.pc = 143 ∧
      word final 32 33 = word initial 32 33*
        ((-1)^(n*m)*word initial 38 39^n/word initial 36 37^m) ∧
      final.indices 1516 = 1-parity ∧ final.indices 1516 ≤ 1 ∧
      (-1 : ℂ)^final.indices 1516 = -((-1 : ℂ)^parity) ∧ final.memory = initial.memory ∧
      (∀ i, 1500 ≤ i → i ≠ 1516 → i ≠ 1541 → final.indices i = initial.indices i) ∧
      (∀ i, 30 ≤ i → i ≠ 32 → i ≠ 33 → final.registers i = initial.registers i) ∧
      ticks ≤ 22*(Nat.clog 2 (n+1)+Nat.clog 2 (m+1)+Nat.clog 2 (n*m+1))+83 := by
  let ready := leadingResult initial
  have alphaReady : word ready 20 21 = word initial 36 37 := (leadingResult_values initial).1
  have betaReady : word ready 22 23 = word initial 38 39 := (leadingResult_values initial).2
  obtain ⟨tf,v,ef,sf,pcF,factorV,memF,ixF,regF,costF⟩ := NLAResultantScalarFactorMachine.factorProgram_correct
    n m {ready with pc := 0} rfl hN hM (by change word ready 20 21 ≠ 0;rw [alphaReady];exact hAlpha)
  have factorValue : word v 28 29 = (-1)^(n*m)*word initial 38 39^n/word initial 36 37^m := by
    change word v 28 29 = (-1)^(n*m)*word ready 22 23^n/word ready 20 21^m at factorV
    simpa only [alphaReady,betaReady] using factorV
  have oldWeight : word v 32 33 = word initial 32 33 := by
    apply Complex.ext
    · change v.registers 32 = initial.registers 32
      exact (regF 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (leadingResult_frame initial 32 (by decide))
    · change v.registers 33 = initial.registers 33
      exact (regF 33 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (leadingResult_frame initial 33 (by decide))
  have parityV : v.indices 1621 = parity :=
    (ixF 1621 (by decide) (by decide) (by decide)).trans hParity
  let product := multiplyResult {v with pc := 0}
  let result := run toggleAssignments {product with pc := 0}
  have value : word result 32 33 = word initial 32 33*
      ((-1)^(n*m)*word initial 38 39^n/word initial 36 37^m) := by
    have h := multiplyResult_value {v with pc := 0}
    change word product 32 33 = word v 32 33*word v 28 29 at h
    rw [oldWeight,factorValue] at h
    simpa [result,word,run_reals] using h
  have parityResult : result.indices 1516 = 1-parity := by
    exact (toggleAssignments_value {product with pc := 0}).trans (congrArg (1-·) parityV)
  obtain ⟨et,st,pcT⟩ := program_correct toggleAssignments {product with pc := 0} rfl
  obtain ⟨em,sm⟩ := multiplyProgram_correct {v with pc := 0} rfl
  obtain ⟨el,sl⟩ := leadingProgram_correct initial hpc
  have lastStage := sequence_execute multiplyProgram (program toggleAssignments) 7 2
    {v with pc := 0} product result em sm et st
  have factorStage := sequence_execute NLAResultantScalarFactorMachine.factorProgram
    (sequence multiplyProgram (program toggleAssignments)) tf (7+1+2)
    {ready with pc := 0} v (relocateState multiplyProgram.length result) ef sf lastStage.1 lastStage.2
  have whole := sequence_execute leadingProgram
    (sequence NLAResultantScalarFactorMachine.factorProgram (sequence multiplyProgram (program toggleAssignments)))
    4 (tf+1+(7+1+2)) initial ready
    (relocateState NLAResultantScalarFactorMachine.factorProgram.length (relocateState multiplyProgram.length result))
    el sl factorStage.1 factorStage.2
  refine ⟨4+1+(tf+1+(7+1+2)),_,whole.1,whole.2,?_,value,parityResult,?_,?_,?_,?_,?_,by omega⟩
  · simp [relocateState,leadingProgram,multiplyProgram,result,run_pc,toggleAssignments,
      NLAResultantScalarFactorMachine.factorProgram_length]
  · exact parityResult.trans_le (toggled_parity parity hp).1
  · change (-1 : ℂ)^result.indices 1516 = _
    rw [parityResult]
    exact (toggled_parity parity hp).2
  · simpa [relocateState,result,product,multiplyResult,run_memory,ready,leadingResult] using memF
  · intro i hi h16 h41
    change result.indices i = initial.indices i
    rw [toggleAssignments_frame _ i h16 h41]
    exact ixF i (by omega) (by omega) (by omega)
  · intro i hi h32 h33
    change result.registers i = initial.registers i
    rw [run_reals,multiplyResult_frame _ i (by omega) h32 h33]
    exact (regF i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (leadingResult_frame initial i (by omega))

theorem weightProgram_in_caller (before after : Program) (stop : Instruction) (n m parity : ℕ) (hp : parity ≤ 1) (initial : MachineState)
    (hpc : initial.pc = before.length) (hN : initial.indices 1130 = n) (hM : initial.indices 1131 = m)
    (hParity : initial.indices 1621 = parity) (hAlpha : word initial 36 37 ≠ 0) :
    ∃ ticks final, execute (embedProgram before weightProgram after stop) ticks initial = some final ∧
      (embedProgram before weightProgram after stop)[final.pc]? = some stop ∧ final.pc = before.length+143 ∧
      word final 32 33 = word initial 32 33*
        ((-1)^(n*m)*word initial 38 39^n/word initial 36 37^m) ∧
      final.indices 1516 = 1-parity ∧ final.indices 1516 ≤ 1 ∧
      (-1 : ℂ)^final.indices 1516 = -((-1 : ℂ)^parity) ∧ final.memory = initial.memory ∧
      (∀ i, 1500 ≤ i → i ≠ 1516 → i ≠ 1541 → final.indices i = initial.indices i) ∧
      (∀ i, 30 ≤ i → i ≠ 32 → i ≠ 33 → final.registers i = initial.registers i) ∧
      ticks ≤ 22*(Nat.clog 2 (n+1)+Nat.clog 2 (m+1)+Nat.clog 2 (n*m+1))+83 := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hRest⟩ := weightProgram_correct n m parity hp
    {initial with pc := 0} rfl hN hM hParity hAlpha
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before weightProgram after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before weightProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hRest⟩

end NLAPolynomialEuclideanWeight
end
