module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdProgramWork

@[expose] public section

/-! Actual first-return parity copy, coefficient scan and stop/continue guard
inside the single recursive controller. Returned C,D are ordinary arrays;
neither their leading values, their zero/degree decision nor a trace is input. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialHalfGcdFirstDecision
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdProgram
open NLAResultantScalarFactorMachine (word)

attribute [local irreducible] rootProgram address blockLengths run NLAPolynomialHalfGcdBranch.branchProgram

theorem first_decision_segment (radix N arena cRel dRel cut : ℕ) (C D : Polynomial ℂ) (hC : C ≠ 0)
    (hDegreeC : C.degree < (N : WithBot ℕ)) (hDegreeD : D.degree < (N : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = address radix 9)
    (hCount : initial.indices 1519 = N) (hArena : initial.indices 1600 = arena)
    (hCRel : initial.indices 1517 = cRel) (hDRel : initial.indices 1518 = dRel)
    (hCut : initial.indices 1515 = cut) (hParity : initial.indices 1621 ≤ 1)
    (hCWords : ∀ i < N, readComplex initial.memory (arena+cRel) i = C.coeff i)
    (hDWords : ∀ i < N, readComplex initial.memory (arena+dRel) i = D.coeff i) :
    ∃ ticks final, execute (rootProgram radix) ticks initial = some final ∧
      final.pc = address radix (if D = 0 ∨ D.natDegree < cut then 21 else 12) ∧
      final.indices 1511 = C.natDegree ∧ final.indices 1512 = D.natDegree ∧
      final.indices 1513 = C.natDegree+1 ∧ final.indices 1514 = (if D = 0 then 0 else D.natDegree+1) ∧
      final.indices 1513 ≤ N ∧ final.indices 1514 ≤ N ∧
      final.indices 1521 = (if D = 0 ∨ D.natDegree < cut then 0 else 1) ∧
      final.indices 1516 = initial.indices 1621 ∧ final.indices 1516 ≤ 1 ∧ final.indices 1550 = 0 ∧
      word final 36 37 = C.leadingCoeff ∧ word final 38 39 = D.leadingCoeff ∧
      word final 32 33 = word initial 32 33 ∧ final.memory = initial.memory ∧
      (∀ i, 1500 ≤ i → i ≠ 1511 → i ≠ 1512 → i ≠ 1513 → i ≠ 1514 → i ≠ 1516 →
        i ≠ 1521 → i ≠ 1540 → i ≠ 1541 → i ≠ 1550 → final.indices i = initial.indices i) ∧
      (∀ i, 40 ≤ i → final.registers i = initial.registers i) ∧ ticks ≤ 24*N+56 := by
  classical
  let copied := run firstParityAssignments {initial with pc := 0}
  have parityCopy : copied.indices 1516 = initial.indices 1621 := by
    simp [copied,firstParityAssignments,run,applyAssignment,value,destination]
  have zeroCopy : copied.indices 1550 = 0 := by
    simp [copied,firstParityAssignments,run,applyAssignment,value,destination]
  have old (i : ℕ) (h16 : i ≠ 1516) (h50 : i ≠ 1550) : copied.indices i = initial.indices i := by
    apply run_index_outside
    simpa [firstParityAssignments,destination] using And.intro h50 h16
  obtain ⟨ec,sc,pcC⟩ := program_correct firstParityAssignments {initial with pc := 0} rfl
  have first := execute_call radix 9 10 (program firstParityAssignments) (by decide) rfl initial copied hpc 2
    (by simpa only [firstParityAssignments,List.length_cons,List.length_nil,copied] using ec) sc
  let ready := callResult radix 9 10 copied
  obtain ⟨tb,vb,eb,sb,pcB,degreeC,degreeD,countC,countD,boundC,boundD,flagB,lcC,lcD,cacheC,cacheD,memB,metaB,regB,costB⟩ :=
    NLAPolynomialHalfGcdBranch.branchProgram_correct N arena cRel dRel cut C D hC hDegreeC hDegreeD
      {ready with pc := 0} rfl
      ((old 1519 (by decide) (by decide)).trans hCount)
      ((old 1600 (by decide) (by decide)).trans hArena)
      ((old 1517 (by decide) (by decide)).trans hCRel)
      ((old 1518 (by decide) (by decide)).trans hDRel)
      ((old 1515 (by decide) (by decide)).trans hCut)
      (by intro i hi;change readComplex copied.memory _ i = _;rw [show copied.memory = initial.memory from run_memory _ _];exact hCWords i hi)
      (by intro i hi;change readComplex copied.memory _ i = _;rw [show copied.memory = initial.memory from run_memory _ _];exact hDWords i hi)
  have second := execute_call radix 10 11 NLAPolynomialHalfGcdBranch.branchProgram (by decide) rfl
    ready vb rfl tb eb sb
  let scanned := callResult radix 10 11 vb
  have zeroB : scanned.indices 1550 = 0 :=
    (metaB 1550 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans zeroCopy
  have parityB : scanned.indices 1516 = initial.indices 1621 :=
    (metaB 1516 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans parityCopy
  have guard := first_stop_execute radix scanned rfl zeroB
  let final : MachineState := {scanned with pc := if 0 < scanned.indices 1521 then address radix 12 else address radix 21}
  have left := NLAScalarTrialSelector.execute_trans (rootProgram radix) 3 (tb+1) initial ready scanned first second
  have whole := NLAScalarTrialSelector.execute_trans (rootProgram radix) (3+(tb+1)) 1 initial scanned final left guard
  refine ⟨3+(tb+1)+1,final,whole,?_,degreeC,degreeD,countC,countD,boundC,boundD,flagB,parityB,
    parityB.trans_le hParity,zeroB,cacheC,cacheD,?_,?_,?_,?_,?_⟩
  · change (if 0 < scanned.indices 1521 then address radix 12 else address radix 21) = _
    change scanned.indices 1521 = _ at flagB
    rw [flagB]
    split <;> simp_all only [Nat.lt_irrefl,ite_true,ite_false,show (0:ℕ)<1 by omega]
  · apply Complex.ext
    · exact (regB 32 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (congrFun (run_reals firstParityAssignments {initial with pc := 0}) 32)
    · exact (regB 33 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (congrFun (run_reals firstParityAssignments {initial with pc := 0}) 33)
  · exact memB.trans (run_memory firstParityAssignments {initial with pc := 0})
  · intro i hi h11 h12 h13 h14 h16 h21 h40 h41 h50
    exact (metaB i hi h11 h12 h13 h14 h21 h40 h41).trans (old i h16 h50)
  · intro i hi
    exact (regB i (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (congrFun (run_reals firstParityAssignments {initial with pc := 0}) i)
  · omega

end NLAPolynomialHalfGcdFirstDecision
end
