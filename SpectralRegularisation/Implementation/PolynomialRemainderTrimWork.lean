module

public import SpectralRegularisation.Implementation.PolynomialEuclideanDivisionWork

@[expose] public section

/-! Actual removal of a computed remainder's zero coefficient padding.
The returned effective count makes the second high-part pair's ordinary
dimensions respect the proved polynomial degree order. -/

noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialRemainderTrim

open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAResultantScalarFactorMachine (word)

def effectiveCount (R : Polynomial ℂ) : ℕ := if R = 0 then 0 else R.natDegree+1
def arguments : List Assignment := [.literal 1540 0,.add 0 1527 1540,.add 15 1600 1526]
def finishAssignments : List Assignment := [.add 1527 16 1540]
def trimProgram : Program := sequence (program arguments) (sequence degreeProgram (program finishAssignments))

theorem effectiveCount_degree (R : Polynomial ℂ) : R.degree < (effectiveCount R : WithBot ℕ) := by
  by_cases hR : R = 0
  · simp [effectiveCount,hR]
  · rw [effectiveCount,ite_eq_right hR,degree_eq_natDegree hR]
    exact_mod_cast Nat.lt_succ_self R.natDegree

theorem effectiveCount_le (R : Polynomial ℂ) (N : ℕ) (hR : R.degree < (N : WithBot ℕ)) :
    effectiveCount R ≤ N := by
  by_cases hz : R = 0
  · simp [effectiveCount,hz]
  · rw [degree_eq_natDegree hz] at hR
    have hlt : R.natDegree < N := by exact_mod_cast hR
    simp only [effectiveCount,ite_eq_right hz]
    omega

theorem trimProgram_length : trimProgram.length = 30 := by
  simp [trimProgram,NLAPolynomialFirstReturn.sequence_length,program_length,arguments,finishAssignments,degreeProgram_length]

theorem arguments_values (s : MachineState) :
    (run arguments s).indices 0 = s.indices 1527 ∧
    (run arguments s).indices 15 = s.indices 1600+s.indices 1526 ∧
    (run arguments s).indices 1540 = 0 := by
  simp [run,applyAssignment,destination,value,arguments]

theorem arguments_frame (s : MachineState) (i : ℕ) (hi : 1500 ≤ i) (h40 : i ≠ 1540) :
    (run arguments s).indices i = s.indices i := by
  apply run_index_outside
  simp [arguments,destination]
  omega

theorem finishAssignments_value (s : MachineState) (hZero : s.indices 1540 = 0) :
    (run finishAssignments s).indices 1527 = s.indices 16 := by
  simp [run,applyAssignment,destination,value,finishAssignments,hZero]

theorem finishAssignments_frame (s : MachineState) (i : ℕ) (hi : i ≠ 1527) :
    (run finishAssignments s).indices i = s.indices i := by
  apply run_index_outside
  simpa [finishAssignments,destination] using hi

theorem trimProgram_correct (N arena rRel : ℕ) (R : Polynomial ℂ) (hR : R.degree < (N : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = 0) (hN : initial.indices 1527 = N)
    (hArena : initial.indices 1600 = arena) (hRel : initial.indices 1526 = rRel)
    (hWords : ∀ i < N, readComplex initial.memory (arena+rRel) i = R.coeff i) :
    ∃ ticks final, execute trimProgram ticks initial = some final ∧ Halted trimProgram final ∧ final.pc = 29 ∧
      final.indices 1527 = effectiveCount R ∧ final.indices 1527 ≤ N ∧
      R.degree < (final.indices 1527 : WithBot ℕ) ∧
      final.indices 1 = R.natDegree ∧ word final 8 9 = R.leadingCoeff ∧
      final.memory = initial.memory ∧
      (∀ i, 1500 ≤ i → i ≠ 1527 → i ≠ 1540 → final.indices i = initial.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = initial.registers i) ∧ ticks ≤ 12*N+16 := by
  let ready := run arguments initial
  obtain ⟨countA,baseA,zeroA⟩ := arguments_values initial
  obtain ⟨td,v,ed,sd,pcD,outD,boundD,countD,costD⟩ := degreeProgram_correct N (arena+rRel) R
    {ready with pc := 0} rfl (countA.trans hN)
    (by change ready.indices 15 = arena+rRel;exact baseA.trans (by rw [hArena,hRel])) hR
    (by intro i hi;change readComplex ready.memory (arena+rRel) i = _;rw [run_memory];exact hWords i hi)
  have zeroV : v.indices 1540 = 0 := (outD.indices 1540 (by decide) (by decide)).trans zeroA
  let result := run finishAssignments {v with pc := 0}
  have countResult : result.indices 1527 = effectiveCount R :=
    (finishAssignments_value {v with pc := 0} zeroV).trans outD.count
  obtain ⟨ef,sf,pcF⟩ := program_correct finishAssignments {v with pc := 0} rfl
  obtain ⟨ea,sa,pcA⟩ := program_correct arguments initial hpc
  have lastStage := sequence_execute degreeProgram (program finishAssignments) td 1
    {ready with pc := 0} v result ed sd ef sf
  have whole := sequence_execute (program arguments) (sequence degreeProgram (program finishAssignments))
    3 (td+1+1) initial ready (relocateState degreeProgram.length result) ea sa lastStage.1 lastStage.2
  refine ⟨3+1+(td+1+1),_,whole.1,whole.2,?_,countResult,?_,?_,?_,?_,?_,?_,?_,by omega⟩
  · simp [relocateState,result,run_pc,program_length,arguments,finishAssignments,degreeProgram_length]
  · exact countResult.trans_le (effectiveCount_le R N hR)
  · change R.degree < (result.indices 1527 : WithBot ℕ)
    rw [countResult]
    exact effectiveCount_degree R
  · exact (finishAssignments_frame _ 1 (by decide)).trans outD.degree
  · apply Complex.ext
    · simpa [word,relocateState,result,run_reals] using outD.leadRe
    · simpa [word,relocateState,result,run_reals] using outD.leadIm
  · simpa [relocateState,result,run_memory,ready] using outD.memory
  · intro i hi h27 h40
    change result.indices i = initial.indices i
    rw [finishAssignments_frame _ i h27,outD.indices i (by omega) (by omega)]
    exact arguments_frame initial i hi h40
  · intro i hi
    change result.registers i = initial.registers i
    rw [run_reals]
    exact (outD.registers i hi).trans (congrFun (run_reals arguments initial) i)

theorem trimProgram_in_caller (before after : Program) (stop : Instruction) (N arena rRel : ℕ) (R : Polynomial ℂ) (hR : R.degree < (N : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = before.length) (hN : initial.indices 1527 = N)
    (hArena : initial.indices 1600 = arena) (hRel : initial.indices 1526 = rRel)
    (hWords : ∀ i < N, readComplex initial.memory (arena+rRel) i = R.coeff i) :
    ∃ ticks final, execute (embedProgram before trimProgram after stop) ticks initial = some final ∧
      (embedProgram before trimProgram after stop)[final.pc]? = some stop ∧ final.pc = before.length+29 ∧
      final.indices 1527 = effectiveCount R ∧ final.indices 1527 ≤ N ∧
      R.degree < (final.indices 1527 : WithBot ℕ) ∧
      final.indices 1 = R.natDegree ∧ word final 8 9 = R.leadingCoeff ∧
      final.memory = initial.memory ∧
      (∀ i, 1500 ≤ i → i ≠ 1527 → i ≠ 1540 → final.indices i = initial.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = initial.registers i) ∧ ticks ≤ 12*N+16 := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hRest⟩ := trimProgram_correct N arena rRel R hR
    {initial with pc := 0} rfl hN hArena hRel hWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before trimProgram after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before trimProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hRest⟩

end NLAPolynomialRemainderTrim
end
