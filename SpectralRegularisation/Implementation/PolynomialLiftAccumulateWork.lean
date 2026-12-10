module

public import SpectralRegularisation.Implementation.PolynomialResultantLiftFactorMachineWork
public import SpectralRegularisation.Implementation.PolynomialEuclideanWeightWork

@[expose] public section

/-! Actual accumulation of a child's normalized scalar weight and the
computed high-part lift factor into its restored parent's scalar weight. -/

noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialLiftAccumulate

open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAResultantScalarFactorMachine (word)

def childMultiplyProgram : Program := [
  .mul 0 18 48 1,.mul 1 19 49 2,.sub 28 0 1 3,
  .mul 0 18 49 4,.mul 1 19 48 5,.add 29 0 1 6,.halt]
def childMultiplyResult (s : MachineState) : MachineState :=
  let re := Function.update s.registers 0 (s.registers 18*s.registers 48)
  let re := Function.update re 1 (s.registers 19*s.registers 49)
  let re := Function.update re 28 (s.registers 18*s.registers 48-s.registers 19*s.registers 49)
  let re := Function.update re 0 (s.registers 18*s.registers 49)
  let re := Function.update re 1 (s.registers 19*s.registers 48)
  {s with pc := 6,registers := Function.update re 29 (s.registers 18*s.registers 49+s.registers 19*s.registers 48)}
def accumulateProgram : Program := sequence NLAPolynomialResultantLiftFactorMachine.liftProgram
  (sequence childMultiplyProgram NLAPolynomialEuclideanWeight.multiplyProgram)

theorem childMultiplyProgram_correct (s : MachineState) (hpc : s.pc = 0) :
    execute childMultiplyProgram 6 s = some (childMultiplyResult s) ∧ Halted childMultiplyProgram (childMultiplyResult s) := by
  constructor
  · simp [execute,step,childMultiplyProgram,childMultiplyResult,hpc]
  · rfl

theorem childMultiplyResult_value (s : MachineState) :
    word (childMultiplyResult s) 28 29 = word s 18 19*word s 48 49 := by
  apply Complex.ext <;> simp [word,childMultiplyResult,Complex.mul_re,Complex.mul_im]

theorem childMultiplyResult_frame (s : MachineState) (i : ℕ) (hi : 2 ≤ i) (h28 : i ≠ 28) (h29 : i ≠ 29) :
    (childMultiplyResult s).registers i = s.registers i := by
  simp [childMultiplyResult,Function.update_of_ne h28,Function.update_of_ne h29,
    Function.update_of_ne (by omega : i ≠ 0),Function.update_of_ne (by omega : i ≠ 1)]

theorem accumulateProgram_length : accumulateProgram.length = 233 := by
  simp [accumulateProgram,NLAPolynomialFirstReturn.sequence_length,childMultiplyProgram,
    NLAPolynomialEuclideanWeight.multiplyProgram,NLAPolynomialResultantLiftFactorMachine.liftProgram_length]

theorem accumulateProgram_correct (k a c : ℕ) (initial : MachineState) (hpc : initial.pc = 0)
    (hK : initial.indices 1160 = k) (hA : initial.indices 1161 = a) (hC : initial.indices 1162 = c)
    (hAlpha : word initial 20 21 ≠ 0) :
    ∃ ticks final, execute accumulateProgram ticks initial = some final ∧ Halted accumulateProgram final ∧ final.pc = 232 ∧
      word final 32 33 = word initial 32 33*
        (((-1)^(k*(a+c))*word initial 30 31^(k*k)*(word initial 22 23/word initial 20 21)^k)*word initial 48 49) ∧
      final.memory = initial.memory ∧
      (∀ i, 1500 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 34 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ NLAPolynomialResultantLiftFactorMachine.liftClock k a c+15 := by
  obtain ⟨tl,v,el,sl,pcL,factorL,memL,ixL,regL,costL⟩ :=
    NLAPolynomialResultantLiftFactorMachine.liftProgram_correct k a c initial hpc hK hA hC hAlpha
  let combined := childMultiplyResult {v with pc := 0}
  let result := NLAPolynomialEuclideanWeight.multiplyResult {combined with pc := 0}
  have childL : word v 48 49 = word initial 48 49 := by
    apply Complex.ext
    · exact regL 48 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact regL 49 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have oldWeight : word combined 32 33 = word initial 32 33 := by
    apply Complex.ext
    · change combined.registers 32 = initial.registers 32
      exact (childMultiplyResult_frame _ 32 (by decide) (by decide) (by decide)).trans
        (regL 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    · change combined.registers 33 = initial.registers 33
      exact (childMultiplyResult_frame _ 33 (by decide) (by decide) (by decide)).trans
        (regL 33 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have childValue := childMultiplyResult_value {v with pc := 0}
  change word combined 28 29 = word v 18 19*word v 48 49 at childValue
  rw [factorL,childL] at childValue
  have value := NLAPolynomialEuclideanWeight.multiplyResult_value {combined with pc := 0}
  change word result 32 33 = word combined 32 33*word combined 28 29 at value
  rw [oldWeight,childValue] at value
  obtain ⟨ec,sc⟩ := childMultiplyProgram_correct {v with pc := 0} rfl
  obtain ⟨em,sm⟩ := NLAPolynomialEuclideanWeight.multiplyProgram_correct {combined with pc := 0} rfl
  have lastStage := sequence_execute childMultiplyProgram NLAPolynomialEuclideanWeight.multiplyProgram 6 7
    {v with pc := 0} combined result ec sc em sm
  have whole := sequence_execute NLAPolynomialResultantLiftFactorMachine.liftProgram
    (sequence childMultiplyProgram NLAPolynomialEuclideanWeight.multiplyProgram) tl (6+1+7)
    initial v (relocateState childMultiplyProgram.length result) el sl lastStage.1 lastStage.2
  refine ⟨tl+1+(6+1+7),_,whole.1,whole.2,?_,value,?_,?_,?_,by omega⟩
  · simp [relocateState,result,NLAPolynomialEuclideanWeight.multiplyResult,childMultiplyProgram,
      NLAPolynomialResultantLiftFactorMachine.liftProgram_length]
  · simpa [relocateState,result,combined,NLAPolynomialEuclideanWeight.multiplyResult,childMultiplyResult] using memL
  · intro i hi
    exact ixL i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro i hi
    change result.registers i = initial.registers i
    rw [NLAPolynomialEuclideanWeight.multiplyResult_frame _ i (by omega) (by omega) (by omega)]
    exact (childMultiplyResult_frame _ i (by omega) (by omega) (by omega)).trans
      (regL i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

def setupAssignments (second : Bool) : List Assignment := [
  .literal 1550 0,.add 1160 (if second then 1528 else 1515) 1550,
  .sub 1161 (if second then 1512 else 1510) (if second then 1528 else 1515),.add 1162 1620 1550]
def alphaProgram (second : Bool) : Program := [
  .copy 20 (if second then 38 else 34) 1,.copy 21 (if second then 39 else 35) 2,
  .copy 22 50 3,.copy 23 51 4,.copy 30 52 5,.copy 31 53 6,.halt]
def alphaResult (second : Bool) (s : MachineState) : MachineState :=
  let re := Function.update s.registers 20 (s.registers (if second then 38 else 34))
  let re := Function.update re 21 (s.registers (if second then 39 else 35))
  let re := Function.update re 22 (s.registers 50)
  let re := Function.update re 23 (s.registers 51)
  let re := Function.update re 30 (s.registers 52)
  {s with pc := 6,registers := Function.update re 31 (s.registers 53)}
def mappedProgram (second : Bool) : Program := sequence (program (setupAssignments second))
  (sequence (alphaProgram second) accumulateProgram)

theorem setupAssignments_values (second : Bool) (s : MachineState) :
    (run (setupAssignments second) s).indices 1160 = s.indices (if second then 1528 else 1515) ∧
    (run (setupAssignments second) s).indices 1161 =
      s.indices (if second then 1512 else 1510)-s.indices (if second then 1528 else 1515) ∧
    (run (setupAssignments second) s).indices 1162 = s.indices 1620 ∧
    (run (setupAssignments second) s).indices 1550 = 0 := by
  cases second <;> simp [setupAssignments,run,applyAssignment,value,destination]

theorem setupAssignments_frame (second : Bool) (s : MachineState) (i : ℕ) (hi : 1500 ≤ i) (h50 : i ≠ 1550) :
    (run (setupAssignments second) s).indices i = s.indices i := by
  apply run_index_outside
  simp [setupAssignments,destination]
  omega

theorem alphaProgram_correct (second : Bool) (s : MachineState) (hpc : s.pc = 0) :
    execute (alphaProgram second) 6 s = some (alphaResult second s) ∧ Halted (alphaProgram second) (alphaResult second s) := by
  constructor
  · cases second <;> simp [execute,step,alphaProgram,alphaResult,hpc]
  · cases second <;> rfl

theorem alphaResult_values (second : Bool) (s : MachineState) :
    word (alphaResult second s) 20 21 = word s (if second then 38 else 34) (if second then 39 else 35) ∧
    word (alphaResult second s) 22 23 = word s 50 51 ∧
    word (alphaResult second s) 30 31 = word s 52 53 ∧
    word (alphaResult second s) 32 33 = word s 32 33 ∧
    word (alphaResult second s) 48 49 = word s 48 49 := by
  cases second <;> simp [word,alphaResult]

theorem alphaResult_frame (second : Bool) (s : MachineState) (i : ℕ) (hi : 32 ≤ i) :
    (alphaResult second s).registers i = s.registers i := by
  simp [alphaResult,Function.update_of_ne (by omega : i ≠ 20),Function.update_of_ne (by omega : i ≠ 21),
    Function.update_of_ne (by omega : i ≠ 22),Function.update_of_ne (by omega : i ≠ 23),
    Function.update_of_ne (by omega : i ≠ 30),Function.update_of_ne (by omega : i ≠ 31)]

theorem mappedProgram_length (second : Bool) : (mappedProgram second).length = 245 := by
  simp [mappedProgram,NLAPolynomialFirstReturn.sequence_length,program_length,setupAssignments,alphaProgram,accumulateProgram_length]

theorem mappedProgram_correct (second : Bool) (initial : MachineState) (hpc : initial.pc = 0)
    (hAlpha : word initial (if second then 38 else 34) (if second then 39 else 35) ≠ 0) :
    let k := initial.indices (if second then 1528 else 1515)
    let a := initial.indices (if second then 1512 else 1510)-k
    let c := initial.indices 1620
    ∃ ticks final, execute (mappedProgram second) ticks initial = some final ∧ Halted (mappedProgram second) final ∧ final.pc = 244 ∧
      word final 32 33 = word initial 32 33*
        (((-1)^(k*(a+c))*word initial 52 53^(k*k)*
          (word initial 50 51/word initial (if second then 38 else 34) (if second then 39 else 35))^k)*word initial 48 49) ∧
      final.memory = initial.memory ∧
      (∀ i, 1500 ≤ i → i ≠ 1550 → final.indices i = initial.indices i) ∧
      (∀ i, 34 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ NLAPolynomialResultantLiftFactorMachine.liftClock k a c+27 := by
  dsimp only
  let k := initial.indices (if second then 1528 else 1515)
  let a := initial.indices (if second then 1512 else 1510)-k
  let c := initial.indices 1620
  let ready := run (setupAssignments second) initial
  let loaded := alphaResult second {ready with pc := 0}
  obtain ⟨kA,aA,cA,zeroA⟩ := setupAssignments_values second initial
  obtain ⟨alphaL,betaL,deltaL,parentL,childL⟩ := alphaResult_values second {ready with pc := 0}
  have alphaLoaded : word loaded 20 21 ≠ 0 := by
    rw [alphaL]
    simpa [ready,word,run_reals] using hAlpha
  obtain ⟨tc,v,ec,sc,pcC,valueC,memC,ixC,regC,costC⟩ :=
    accumulateProgram_correct k a c {loaded with pc := 0} rfl kA aA cA alphaLoaded
  have value : word v 32 33 = word initial 32 33*
      (((-1)^(k*(a+c))*word initial 52 53^(k*k)*
        (word initial 50 51/word initial (if second then 38 else 34) (if second then 39 else 35))^k)*word initial 48 49) := by
    change word v 32 33 = word loaded 32 33*
      (((-1)^(k*(a+c))*word loaded 30 31^(k*k)*(word loaded 22 23/word loaded 20 21)^k)*word loaded 48 49) at valueC
    rw [parentL,deltaL,betaL,alphaL,childL] at valueC
    simpa [ready,word,run_reals] using valueC
  obtain ⟨el,sl⟩ := alphaProgram_correct second {ready with pc := 0} rfl
  obtain ⟨ea,sa,pcA⟩ := program_correct (setupAssignments second) initial hpc
  have lastStage := sequence_execute (alphaProgram second) accumulateProgram 6 tc
    {ready with pc := 0} loaded v el sl ec sc
  have whole := sequence_execute (program (setupAssignments second)) (sequence (alphaProgram second) accumulateProgram)
    4 (6+1+tc) initial ready (relocateState (alphaProgram second).length v) ea sa lastStage.1 lastStage.2
  refine ⟨4+1+(6+1+tc),_,whole.1,whole.2,?_,value,?_,?_,?_,?_⟩
  · simp [relocateState,program_length,setupAssignments,alphaProgram,pcC]
  · simpa [relocateState,loaded,alphaResult,ready,run_memory] using memC
  · intro i hi h50
    exact (ixC i hi).trans (setupAssignments_frame second initial i hi h50)
  · intro i hi
    exact (regC i hi).trans ((alphaResult_frame second _ i (by omega)).trans
      (congrFun (run_reals (setupAssignments second) initial) i))
  · dsimp [k,a,c] at costC ⊢
    omega

theorem mappedProgram_in_caller (second : Bool) (before after : Program) (stop : Instruction)
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hAlpha : word initial (if second then 38 else 34) (if second then 39 else 35) ≠ 0) :
    let k := initial.indices (if second then 1528 else 1515)
    let a := initial.indices (if second then 1512 else 1510)-k
    let c := initial.indices 1620
    ∃ ticks final, execute (embedProgram before (mappedProgram second) after stop) ticks initial = some final ∧
      (embedProgram before (mappedProgram second) after stop)[final.pc]? = some stop ∧ final.pc = before.length+244 ∧
      word final 32 33 = word initial 32 33*
        (((-1)^(k*(a+c))*word initial 52 53^(k*k)*
          (word initial 50 51/word initial (if second then 38 else 34) (if second then 39 else 35))^k)*word initial 48 49) ∧
      final.memory = initial.memory ∧
      (∀ i, 1500 ≤ i → i ≠ 1550 → final.indices i = initial.indices i) ∧
      (∀ i, 34 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ NLAPolynomialResultantLiftFactorMachine.liftClock k a c+27 := by
  dsimp only
  obtain ⟨ticks,final,hRun,hHalt,hPc,hRest⟩ := mappedProgram_correct second {initial with pc := 0} rfl hAlpha
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before (mappedProgram second) after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before (mappedProgram second) after stop final hHalt,
    congrArg (before.length+·) hPc,hRest⟩

end NLAPolynomialLiftAccumulate
end
