module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdProgramWork

@[expose] public section

/-! Actual allocation and scalar initialization for both recursive base cases.
The identity and constant Euclidean-transform writers are reused unchanged. -/

noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialHalfGcdBase
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial
open NLAPolynomialHalfGcdProgram
open NLAPolynomialHalfGcdAlgebra
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAResultantScalarFactorMachine (word)
open NLAPolynomialFirstReturn (sequence sequence_execute)

attribute [local irreducible] run NLAPolynomialFirstReturn.sequence
  NLAPolynomialConstantTransformMachine.constantProgram
  NLAPolynomialTransformScalarWriter.identityProgram

def leafTransform (constant : Bool) (s : MachineState) : Transform ℂ :=
  if constant then step (C (word s 34 35/word s 38 39)) else identity

def scalarState (constant : Bool) (s : MachineState) : MachineState :=
  if constant then
    let re := Function.update s.registers 20 (s.registers 34)
    let re := Function.update re 21 (s.registers 35)
    let re := Function.update re 22 (s.registers 38)
    let re := Function.update re 23 (s.registers 39)
    let re := Function.update re 36 (s.registers 38)
    {s with pc := 6,registers := Function.update re 37 (s.registers 39)}
  else
    let re := Function.update s.registers 36 (s.registers 34)
    {s with pc := 2,registers := Function.update re 37 (s.registers 35)}

theorem leafAssignments_values (constant : Bool) (s : MachineState) :
    let v := run (leafAssignments constant) s
    v.indices 1400 = s.indices 1600+s.indices 1601 ∧ v.indices 1608 = s.indices 1601 ∧
      v.indices 1609 = 1 ∧ v.indices 1601 = s.indices 1601+8 ∧
      v.indices 1511 = (if constant then 0 else s.indices 1510) ∧
      v.indices 1516 = (if constant then 1 else 0) := by
  cases constant <;> simp [leafAssignments,run,applyAssignment,value,destination]

theorem leafAssignments_frame (constant : Bool) (s : MachineState) (i : ℕ)
    (hi : 1500 ≤ i) (h11 : i ≠ 1511) (h16 : i ≠ 1516) (h50 : i ≠ 1550)
    (h51 : i ≠ 1551) (h52 : i ≠ 1552) (h1 : i ≠ 1601) (h8 : i ≠ 1608) (h9 : i ≠ 1609) :
    (run (leafAssignments constant) s).indices i = s.indices i := by
  apply run_index_outside
  simp [leafAssignments,destination]
  omega

theorem leafScalars_execute (constant : Bool) (s : MachineState) (hpc : s.pc = 0) :
    execute (leafScalars constant) (if constant then 6 else 2) s = some (scalarState constant s) ∧
      Halted (leafScalars constant) (scalarState constant s) := by
  cases constant <;> constructor <;> simp [leafScalars,scalarState,execute,DeterministicSpectralRegularisation.step,Halted,hpc]

theorem scalarState_values (constant : Bool) (s : MachineState) :
    word (scalarState constant s) 32 33 = word s 32 33 ∧
      word (scalarState constant s) 36 37 = (if constant then word s 38 39 else word s 34 35) ∧
      (constant = true → word (scalarState constant s) 20 21 = word s 34 35 ∧
        word (scalarState constant s) 22 23 = word s 38 39) := by
  cases constant <;> simp [scalarState,word]

theorem scalarState_frame (constant : Bool) (s : MachineState) (i : ℕ) (hi : 38 ≤ i) :
    (scalarState constant s).registers i = s.registers i := by
  have h20 : i ≠ 20 := by omega
  have h21 : i ≠ 21 := by omega
  have h22 : i ≠ 22 := by omega
  have h23 : i ≠ 23 := by omega
  have h36 : i ≠ 36 := by omega
  have h37 : i ≠ 37 := by omega
  cases constant <;> simp [scalarState,Function.update_of_ne h20,Function.update_of_ne h21,
    Function.update_of_ne h22,Function.update_of_ne h23,Function.update_of_ne h36,Function.update_of_ne h37]

theorem kernel_correct (constant : Bool) (s : MachineState)
    (hBeta : constant = true → word s 38 39 ≠ 0) :
    let ready := scalarState constant s
    let kernel := if constant then NLAPolynomialConstantTransformMachine.constantProgram
      else NLAPolynomialTransformScalarWriter.identityProgram
    ∃ ticks final, execute kernel ticks {ready with pc := 0} = some final ∧ Halted kernel final ∧
      final.pc = kernel.length-1 ∧
      TransformWords final.memory (s.indices 1400) 1 (leafTransform constant s) ∧
      (∀ x, x < s.indices 1400 ∨ s.indices 1400+8 ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1500 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = ready.registers i) ∧
      ticks ≤ (if constant then 168 else 27) := by
  dsimp only
  cases constant with
  | false =>
    obtain ⟨v,he,hh,hpc,hWords,hm,hi,hr⟩ :=
      NLAPolynomialTransformScalarWriter.identityProgram_correct {(scalarState false s) with pc := 0} rfl
    refine ⟨27,v,he,hh,?_,hWords,hm,?_,?_,le_rfl⟩
    · simpa [NLAPolynomialTransformScalarWriter.identityProgram_length] using hpc
    · intro i hlo
      simpa [scalarState] using hi i (by omega) (by omega) (by omega)
    · intro i hlo
      exact hr i (by omega)
  | true =>
    obtain ⟨_,_,hWordsReady⟩ := scalarState_values true s
    obtain ⟨ha,hb⟩ := hWordsReady rfl
    have hNonzero : word (scalarState true s) 22 23 ≠ 0 := by rw [hb];exact hBeta rfl
    obtain ⟨ticks,v,he,hh,hpc,ht,hWords,hm,hi,hr⟩ :=
      NLAPolynomialConstantTransformMachine.constantProgram_correct {(scalarState true s) with pc := 0} rfl hNonzero
    have hValue : TransformWords v.memory (s.indices 1400) 1 (leafTransform true s) := by
      change TransformWords v.memory (s.indices 1400) 1 (step (C (word (scalarState true s) 20 21/word (scalarState true s) 22 23))) at hWords
      simpa only [ha,hb,leafTransform,ite_true] using hWords
    refine ⟨ticks,v,he,hh,?_,hValue,hm,?_,hr,ht⟩
    · simpa [NLAPolynomialConstantTransformMachine.constantProgram_length] using hpc
    · intro i hlo
      simpa [scalarState] using hi i (by omega) (by omega) (by omega) (by omega) (by omega)

theorem leafProgram_correct (constant : Bool) (initial : MachineState) (hpc : initial.pc = 0)
    (hBeta : constant = true → word initial 38 39 ≠ 0) :
    let out := initial.indices 1600+initial.indices 1601
    ∃ ticks final, execute (leafProgram constant) ticks initial = some final ∧ Halted (leafProgram constant) final ∧
      final.pc = (leafProgram constant).length-1 ∧
      final.indices 1608 = initial.indices 1601 ∧ final.indices 1609 = 1 ∧
      final.indices 1601 = initial.indices 1601+8 ∧
      final.indices 1511 = (if constant then 0 else initial.indices 1510) ∧
      final.indices 1516 = (if constant then 1 else 0) ∧
      word final 32 33 = word initial 32 33 ∧
      word final 36 37 = (if constant then word initial 38 39 else word initial 34 35) ∧
      TransformWords final.memory out 1 (leafTransform constant initial) ∧
      (∀ x, x < out ∨ out+8 ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1500 ≤ i → i ≠ 1511 → i ≠ 1516 → i ≠ 1550 → i ≠ 1551 → i ≠ 1552 →
        i ≠ 1601 → i ≠ 1608 → i ≠ 1609 → final.indices i = initial.indices i) ∧
      (∀ i, 38 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ (if constant then 185 else 40) := by
  dsimp only
  let allocated := run (leafAssignments constant) initial
  let prepared := scalarState constant {allocated with pc := 0}
  let kernel := if constant then NLAPolynomialConstantTransformMachine.constantProgram
    else NLAPolynomialTransformScalarWriter.identityProgram
  obtain ⟨baseA,matrixA,countA,frontA,degreeA,parityA⟩ := leafAssignments_values constant initial
  change allocated.indices 1400 = initial.indices 1600+initial.indices 1601 at baseA
  obtain ⟨tk,v,ek,sk,pcK,wordsK,memK,metaK,regK,costK⟩ :=
    kernel_correct constant {allocated with pc := 0} (by
      intro h
      simpa only [allocated,word,run_reals] using hBeta h)
  obtain ⟨es,ss⟩ := leafScalars_execute constant {allocated with pc := 0} rfl
  obtain ⟨ea,sa,pcA⟩ := program_correct (leafAssignments constant) initial hpc
  have kernelMeta (i : ℕ) (hi : 1500 ≤ i) : v.indices i = allocated.indices i :=
    metaK i hi
  have kernelWeight : word v 32 33 = word initial 32 33 := by
    change Complex.mk (v.registers 32) (v.registers 33) = _
    rw [regK 32 (by decide),regK 33 (by decide)]
    exact (scalarState_values constant _).1.trans (by simp only [allocated,word,run_reals])
  have kernelLeading : word v 36 37 = (if constant then word initial 38 39 else word initial 34 35) := by
    change Complex.mk (v.registers 36) (v.registers 37) = _
    rw [regK 36 (by decide),regK 37 (by decide)]
    simpa only [allocated,word,run_reals] using (scalarState_values constant {allocated with pc := 0}).2.1
  have last := sequence_execute (leafScalars constant) kernel (if constant then 6 else 2) tk
    {allocated with pc := 0} prepared v es ss ek sk
  have all := sequence_execute (program (leafAssignments constant)) (sequence (leafScalars constant) kernel)
    9 ((if constant then 6 else 2)+1+tk) initial allocated
    (relocateState (leafScalars constant).length v)
      (by simpa only [leafAssignments,List.length_cons,List.length_nil,allocated] using ea) sa last.1 last.2
  refine ⟨9+1+((if constant then 6 else 2)+1+tk),_,all.1,all.2,?_,
    (kernelMeta 1608 (by decide)).trans matrixA,(kernelMeta 1609 (by decide)).trans countA,
    (kernelMeta 1601 (by decide)).trans frontA,(kernelMeta 1511 (by decide)).trans degreeA,
    (kernelMeta 1516 (by decide)).trans parityA,kernelWeight,kernelLeading,?_,?_,?_,?_,?_⟩
  · have lengthA : (program (leafAssignments constant)).length = 10 := by simp [program_length,leafAssignments]
    have lengthS : (leafScalars constant).length = if constant then 7 else 3 := by cases constant <;> rfl
    change (relocateState _ (relocateState _ v)).pc = _
    simp only [relocateState,lengthA,lengthS,leafProgram,NLAPolynomialFirstReturn.sequence_length]
    cases constant <;> simp_all only [Bool.false_eq_true,ite_false,ite_true,
      NLAPolynomialConstantTransformMachine.constantProgram_length,NLAPolynomialTransformScalarWriter.identityProgram_length]
  · change TransformWords v.memory _ 1 _
    rw [baseA] at wordsK
    simpa only [allocated,leafTransform,word,run_reals] using wordsK
  · intro x hx
    change v.memory x = initial.memory x
    exact (memK x (by simpa only [baseA] using hx)).trans (congrFun (run_memory _ _) x)
  · intro i hi h11 h16 h50 h51 h52 h1 h8 h9
    exact (kernelMeta i hi).trans (leafAssignments_frame constant initial i hi h11 h16 h50 h51 h52 h1 h8 h9)
  · intro i hi
    change v.registers i = initial.registers i
    exact (regK i (by omega)).trans ((scalarState_frame constant _ i hi).trans (congrFun (run_reals _ _) i))
  · cases constant <;> simp_all only [Bool.false_eq_true,ite_false,ite_true] <;> omega

end NLAPolynomialHalfGcdBase
end
