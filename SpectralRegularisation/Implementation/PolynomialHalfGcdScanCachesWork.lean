module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdFirstDecisionWork

@[expose] public section

/-! Stronger output ABI for the author's frozen branch and first-decision
proofs: preserve their actual computed degree caches1130/1131 explicitly.
The coefficient scans, decisions, program definitions, costs and proofs are
reused from those original modules; no algorithm or backend changes. The
extra data are required by the subsequent actual scalar weight call. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialHalfGcdScanCaches
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdBranch NLAPolynomialHalfGcdProgram
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAResultantScalarFactorMachine (word)
attribute [local irreducible] rootProgram address blockLengths

theorem branchProgram_with_caches (N arena cRel dRel cut : ℕ) (C D : Polynomial ℂ) (hC : C ≠ 0)
    (hDegreeC : C.degree < (N : WithBot ℕ)) (hDegreeD : D.degree < (N : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = 0) (hCount : initial.indices 1519 = N)
    (hArena : initial.indices 1600 = arena) (hCRel : initial.indices 1517 = cRel)
    (hDRel : initial.indices 1518 = dRel) (hCut : initial.indices 1515 = cut)
    (hCWords : ∀ i < N, readComplex initial.memory (arena+cRel) i = C.coeff i)
    (hDWords : ∀ i < N, readComplex initial.memory (arena+dRel) i = D.coeff i) :
    ∃ ticks final, execute branchProgram ticks initial = some final ∧ Halted branchProgram final ∧ final.pc = 78 ∧
      final.indices 1130 = C.natDegree ∧ final.indices 1131 = D.natDegree ∧
      final.indices 1511 = C.natDegree ∧ final.indices 1512 = D.natDegree ∧
      final.indices 1513 = C.natDegree+1 ∧ final.indices 1514 = (if D = 0 then 0 else D.natDegree+1) ∧
      final.indices 1513 ≤ N ∧ final.indices 1514 ≤ N ∧
      final.indices 1521 = (if D = 0 ∨ D.natDegree < cut then 0 else 1) ∧
      word final 20 21 = C.leadingCoeff ∧ word final 22 23 = D.leadingCoeff ∧
      word final 36 37 = C.leadingCoeff ∧ word final 38 39 = D.leadingCoeff ∧
      final.memory = initial.memory ∧
      (∀ i, 1500 ≤ i → i ≠ 1511 → i ≠ 1512 → i ≠ 1513 → i ≠ 1514 → i ≠ 1521 → i ≠ 1540 → i ≠ 1541 →
        final.indices i = initial.indices i) ∧
      (∀ i, 24 ≤ i → i ≠ 36 → i ≠ 37 → i ≠ 38 → i ≠ 39 → final.registers i = initial.registers i) ∧
      ticks ≤ 24*N+51 := by
  let ready := run scanAssignments initial
  obtain ⟨countC,countD,ptrC,ptrD,zeroS⟩ := scanAssignments_values initial
  obtain ⟨ts,v,es,ss,pcS,degreeC,degreeD,leadC,leadD,zeroFlag,trimD,memS,ixS,regS,costS⟩ :=
    NLAPolynomialResultantInputScan.scanProgram_correct N N (arena+cRel) (arena+dRel) C D hDegreeC hDegreeD
      {ready with pc := 0} rfl (countC.trans hCount) (countD.trans hCount)
      (by simpa [ready,hArena,hCRel] using ptrC) (by simpa [ready,hArena,hDRel] using ptrD) hCWords hDWords
  have zeroV : v.indices 1540 = 0 :=
    (ixS 1540 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans zeroS
  have cutV : v.indices 1515 = cut := by
    rw [ixS 1515 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact (scanAssignments_frame initial 1515 (by decide) (by decide)).trans hCut
  obtain ⟨td,ed,sd,costD⟩ := decisionProgram_correct {v with pc := 0} rfl zeroV
  obtain ⟨el,sl⟩ := leadingProgram_correct {decisionResult {v with pc := 0} with pc := 0} rfl
  have inner := sequence_execute decisionProgram leadingProgram td 4 {v with pc := 0}
    (decisionResult {v with pc := 0}) (leadingResult {decisionResult {v with pc := 0} with pc := 0}) ed sd el sl
  have middle := sequence_execute (NLAPolynomialResultantInputScan.prefixProgram [.halt]) (sequence decisionProgram leadingProgram)
    ts (td+1+4) {ready with pc := 0} v (relocateState decisionProgram.length
      (leadingResult {decisionResult {v with pc := 0} with pc := 0})) es ss inner.1 inner.2
  obtain ⟨er,sr,pcR⟩ := program_correct scanAssignments initial hpc
  have whole := sequence_execute (program scanAssignments)
    (sequence (NLAPolynomialResultantInputScan.prefixProgram [.halt]) (sequence decisionProgram leadingProgram))
    5 (ts+1+(td+1+4)) initial ready
    (relocateState (NLAPolynomialResultantInputScan.prefixProgram [.halt]).length
      (relocateState decisionProgram.length (leadingResult {decisionResult {v with pc := 0} with pc := 0})))
    er sr middle.1 middle.2
  have countBoundC : C.natDegree+1 ≤ N := by
    have hc' := hDegreeC
    rw [Polynomial.degree_eq_natDegree hC] at hc'
    have hlt : C.natDegree < N := by exact_mod_cast hc'
    omega
  have countBoundD : (if D = 0 then 0 else D.natDegree+1) ≤ N := by
    by_cases hD : D = 0
    · simp [hD]
    · have hd' := hDegreeD
      rw [Polynomial.degree_eq_natDegree hD] at hd'
      have hlt : D.natDegree < N := by exact_mod_cast hd'
      simp only [ite_eq_right hD]
      omega
  have flag : decisionValue {v with pc := 0} = (if D = 0 ∨ D.natDegree < cut then 0 else 1) := by
    by_cases hD : D = 0 <;> simp [decisionValue,trimD,degreeD,cutV,hD]
  refine ⟨5+1+(ts+1+(td+1+4)),_,whole.1,whole.2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by omega⟩
  · simp [relocateState,program_length,scanAssignments,NLAPolynomialResultantInputScan.prefixProgram_length,
      decisionProgram,leadingResult]
  · simpa [relocateState,leadingResult,decisionResult,decisionReady] using degreeC
  · simpa [relocateState,leadingResult,decisionResult,decisionReady] using degreeD
  · simpa [relocateState,leadingResult,decisionResult,decisionReady] using degreeC
  · simpa [relocateState,leadingResult,decisionResult,decisionReady] using degreeD
  · simp [relocateState,leadingResult,decisionResult,decisionReady,degreeC]
  · simpa [relocateState,leadingResult,decisionResult,decisionReady] using trimD
  · simpa [relocateState,leadingResult,decisionResult,decisionReady,degreeC] using countBoundC
  · simpa [relocateState,leadingResult,decisionResult,decisionReady,trimD] using countBoundD
  · simpa [relocateState,leadingResult,decisionResult] using flag
  · simpa [word,relocateState,leadingResult,decisionResult,decisionReady] using leadC
  · simpa [word,relocateState,leadingResult,decisionResult,decisionReady] using leadD
  · simpa [word,relocateState,leadingResult,decisionResult,decisionReady] using leadC
  · simpa [word,relocateState,leadingResult,decisionResult,decisionReady] using leadD
  · simpa [relocateState,leadingResult,decisionResult,decisionReady,ready,run_memory] using memS
  · intro i hi h11 h12 h13 h14 h21 h40 h41
    change (decisionResult {v with pc := 0}).indices i = initial.indices i
    rw [decisionResult_frame _ i hi h11 h12 h13 h14 h21 h41]
    change v.indices i = initial.indices i
    rw [ixS i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact scanAssignments_frame initial i hi h40
  · intro i hi h36 h37 h38 h39
    change (leadingResult {decisionResult {v with pc := 0} with pc := 0}).registers i = initial.registers i
    rw [leadingResult_frame _ i h36 h37 h38 h39]
    exact regS i hi


attribute [local irreducible] NLAPolynomialHalfGcdBranch.branchProgram
theorem first_decision_with_caches (radix N arena cRel dRel cut : ℕ) (C D : Polynomial ℂ) (hC : C ≠ 0)
    (hDegreeC : C.degree < (N : WithBot ℕ)) (hDegreeD : D.degree < (N : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = address radix 9)
    (hCount : initial.indices 1519 = N) (hArena : initial.indices 1600 = arena)
    (hCRel : initial.indices 1517 = cRel) (hDRel : initial.indices 1518 = dRel)
    (hCut : initial.indices 1515 = cut) (hParity : initial.indices 1621 ≤ 1)
    (hCWords : ∀ i < N, readComplex initial.memory (arena+cRel) i = C.coeff i)
    (hDWords : ∀ i < N, readComplex initial.memory (arena+dRel) i = D.coeff i) :
    ∃ ticks final, execute (rootProgram radix) ticks initial = some final ∧
      final.pc = address radix (if D = 0 ∨ D.natDegree < cut then 21 else 12) ∧
      final.indices 1130 = C.natDegree ∧ final.indices 1131 = D.natDegree ∧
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
  obtain ⟨tb,vb,eb,sb,pcB,cacheDegreeC,cacheDegreeD,degreeC,degreeD,countC,countD,boundC,boundD,flagB,lcC,lcD,cacheC,cacheD,memB,metaB,regB,costB⟩ :=
    branchProgram_with_caches N arena cRel dRel cut C D hC hDegreeC hDegreeD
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
  refine ⟨3+(tb+1)+1,final,whole,?_,cacheDegreeC,cacheDegreeD,degreeC,degreeD,countC,countD,boundC,boundD,flagB,parityB,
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


end NLAPolynomialHalfGcdScanCaches
end
