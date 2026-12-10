module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdRunSpecWork

@[expose] public section

/-! Actual node scan and initial guard prepare the nonbase call from raw
NodeInputs. Degree/leading caches, cleared fields, weight1 and the branch
address are all produced by the SAME program, not assumed as input words. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialHalfGcdNodeEntry
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdProgram NLAPolynomialHalfGcdRunSpec
open NLAResultantScalarFactorMachine (word)

attribute [local irreducible] rootProgram address blockLengths NLAPolynomialHalfGcdNodeStart.startProgram

theorem nonbase_entry (radix B : ℕ) (f g : Polynomial ℂ) (initial : MachineState)
    (input : NodeInputs radix B f g initial) (hg : g ≠ 0) (hNonconstant : 0 < f.natDegree) :
    ∃ ticks ready, execute (rootProgram radix) ticks initial = some ready ∧ ready.pc = address radix 4 ∧
      NodeInputs radix B f g {ready with pc := 0} ∧ ready.indices 1501 = g.natDegree+1 ∧
      ready.indices 1504 = ready.indices 1601 ∧ ready.indices 1510 = f.natDegree ∧
      (∀ i, 1505 ≤ i → i ≤ 1530 → i ≠ 1510 → ready.indices i = 0) ∧
      word ready 32 33 = 1 ∧ word ready 34 35 = f.leadingCoeff ∧ word ready 38 39 = g.leadingCoeff ∧
      ready.memory = initial.memory ∧
      (∀ i, 1531 ≤ i → i ≠ 1550 → i ≠ 1551 → ready.indices i = initial.indices i) ∧
      (∀ i, 40 ≤ i → ready.registers i = initial.registers i) ∧
      ticks ≤ 12*((f.natDegree+1)+initial.indices 1501)+83 := by
  have fDegree : f.degree < ((f.natDegree+1 : ℕ) : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self f.natDegree)
  obtain ⟨ts,vs,es,ss,pcS,nS,mS,nBound,mBound,orderS,fPointer,gPointer,workS,degreeS,clearS,
    weightS,leadingS,unusedS,leadingGS,memS,metaS,regS,costS⟩ :=
    NLAPolynomialHalfGcdNodeStart.startProgram_correct (f.natDegree+1) (initial.indices 1501) f g fDegree
      input.second_support input.first_nonzero input.degree_order initial input.pc input.first_count rfl input.first_words input.second_words
  let scanned := callResult radix 0 1 vs
  have sourceState : {initial with pc := 0} = initial := by rw [←input.pc]
  have first := execute_call radix 0 1 NLAPolynomialHalfGcdNodeStart.startProgram (by decide) rfl initial vs
    (by simpa [address] using input.pc) ts (by simpa only [sourceState] using es) ss
  obtain ⟨tg,eg,costG⟩ := initial_guard_execute radix scanned rfl
  let ready := guarded radix scanned
  have copy (i : ℕ) (h50 : i ≠ 1550) (h51 : i ≠ 1551) : ready.indices i = vs.indices i := by
    change Function.update (Function.update scanned.indices 1550 0) 1551 2 i = vs.indices i
    rw [Function.update_of_ne h51,Function.update_of_ne h50]
    rfl
  have firstCount : ready.indices 1500 = f.natDegree+1 := (copy 1500 (by decide) (by decide)).trans nS
  have secondCount : ready.indices 1501 = g.natDegree+1 := by
    rw [copy 1501 (by decide) (by decide),mS]
    simp only [hg,ite_false]
  have pcReady : ready.pc = address radix 4 := by
    change (if scanned.indices 1501 = 0 then address radix 2 else if scanned.indices 1500 < 2 then address radix 3 else address radix 4) = _
    have gs : scanned.indices 1501 = g.natDegree+1 := by
      change vs.indices 1501 = g.natDegree+1
      rw [mS]
      simp only [hg,ite_false]
    have fs : scanned.indices 1500 = f.natDegree+1 := nS
    simp only [gs,fs,show ¬g.natDegree+1=0 by omega,show ¬f.natDegree+1<2 by omega,ite_false]
  have old (i : ℕ) (hi : 1531 ≤ i) (h50 : i ≠ 1550) (h51 : i ≠ 1551) : ready.indices i = initial.indices i :=
    (copy i h50 h51).trans (metaS i hi h50 h51)
  have arena : ready.indices 1600 = initial.indices 1600 := old 1600 (by decide) (by decide) (by decide)
  have frontier : ready.indices 1601 = initial.indices 1601 := old 1601 (by decide) (by decide) (by decide)
  have stack : ready.indices 1605 = initial.indices 1605 := old 1605 (by decide) (by decide) (by decide)
  have fRel : ready.indices 1502 = initial.indices 1502 := (copy 1502 (by decide) (by decide)).trans fPointer
  have gRel : ready.indices 1503 = initial.indices 1503 := (copy 1503 (by decide) (by decide)).trans gPointer
  have trimBound : ready.indices 1501 ≤ initial.indices 1501 := by rw [copy 1501 (by decide) (by decide)];exact mBound
  have memory : ready.memory = initial.memory := memS
  have preparedInput : NodeInputs radix B f g {ready with pc := 0} := by
    refine {
      pc := rfl
      first_nonzero := input.first_nonzero
      degree_order := input.degree_order
      first_count := firstCount
      second_count := ?_
      second_support := ?_
      first_before := ?_
      second_before := ?_
      first_words := ?_
      second_words := ?_
      arena_room := ?_
      encoded_room := ?_ }
    · exact trimBound.trans input.second_count
    · change g.degree < (ready.indices 1501 : WithBot ℕ)
      rw [secondCount,degree_eq_natDegree hg]
      exact_mod_cast Nat.lt_succ_self g.natDegree
    · change ready.indices 1502+2*(f.natDegree+1) ≤ ready.indices 1601
      rw [fRel,frontier]
      exact input.first_before
    · change ready.indices 1503+2*ready.indices 1501 ≤ ready.indices 1601
      rw [gRel,frontier]
      have h:=input.second_before
      omega
    · intro i hi
      change readComplex ready.memory (ready.indices 1600+ready.indices 1502) i = _
      rw [memory,arena,fRel]
      exact input.first_words i hi
    · intro i hi
      change readComplex ready.memory (ready.indices 1600+ready.indices 1503) i = _
      rw [memory,arena,gRel]
      exact input.second_words i (hi.trans_le trimBound)
    · change ready.indices 1600+ready.indices 1601+(10000*(radix+1))*(f.natDegree+1)^2 ≤ ready.indices 1605
      rw [arena,frontier,stack]
      exact input.arena_room
    · change ready.indices 1601+(10000*(radix+1))*(f.natDegree+1)^2 ≤ B
      rw [frontier]
      exact input.encoded_room
  have whole := NLAScalarTrialSelector.execute_trans _ (ts+1) tg initial scanned ready first eg
  refine ⟨ts+1+tg,ready,whole,pcReady,preparedInput,secondCount,?_,?_,?_,weightS,leadingS,leadingGS,memory,old,regS,by omega⟩
  · rw [copy 1504 (by decide) (by decide),frontier]
    exact workS
  · exact (copy 1510 (by decide) (by decide)).trans degreeS
  · intro i hi hj hn
    exact (copy i (by omega) (by omega)).trans (clearS i hi hj hn)

end NLAPolynomialHalfGcdNodeEntry
end
