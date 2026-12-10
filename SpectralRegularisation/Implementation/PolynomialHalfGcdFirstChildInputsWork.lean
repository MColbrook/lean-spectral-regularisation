module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdRunSpecWork

@[expose] public section

/-! Actual first recursive call derives the smaller child's full NodeInputs,
including relative arena/encoding room. The parent is at its already scanned
call block; its scan-degree, alignment and cleared-cache facts must be supplied
by the actual preceding node-entry/guard composition. No child run is input. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialHalfGcdFirstChildInputs
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdProgram NLAPolynomialHalfGcdRunSpec
open NLAPolynomialHalfGcdBounds NLAPolynomialHalfGcdLeading NLAPolynomialHalfGcdLift
open NLAPolynomialFirstChildEntry (parentMetadata)

attribute [local irreducible] rootProgram address blockLengths NLAPolynomialFirstChildCall.callProgram

theorem first_child_inputs (radix B : ℕ) (f g : Polynomial ℂ) (parent : MachineState)
    (input : NodeInputs radix B f g {parent with pc := 0}) (hNonconstant : 0 < f.natDegree)
    (hpc : parent.pc = address radix 4) (hDegree : parent.indices 1510 = f.natDegree)
    (hWork : parent.indices 1504 = parent.indices 1601)
    (hCleared : ∀ i, 1505 ≤ i → i ≤ 1530 → i ≠ 1510 → parent.indices i = 0) :
    let P := f.natDegree+1
    let M := parent.indices 1501
    let m := P/2
    let newFrontier := parent.indices 1601+2*((P-m)+(M-m))
    ∃ ticks child, execute (rootProgram radix) ticks parent = some child ∧
      NodeInputs radix B (highPart m f) (highPart m g) child ∧
      (highPart m f).natDegree < f.natDegree ∧
      child.indices 1590 = parent.indices 1590+39 ∧ child.indices 1600 = parent.indices 1600 ∧
      child.indices 1605 = parent.indices 1605 ∧ child.indices 1601 = newFrontier ∧
      (∀ i < 31, parentMetadata parent m i ≤ B) ∧
      (∀ i < 31, child.memory (parent.indices 1605+parent.indices 1590+i) = (parentMetadata parent m i : ℝ)) ∧
      (∀ i < 8, child.memory (parent.indices 1605+parent.indices 1590+31+i) = parent.registers (32+i)) ∧
      (∀ x, (x < parent.indices 1600+parent.indices 1601 ∨ parent.indices 1600+newFrontier ≤ x) →
        (x < parent.indices 1605+parent.indices 1590 ∨ parent.indices 1605+parent.indices 1590+39 ≤ x) →
        child.memory x = parent.memory x) ∧
      (∀ i, 1700 ≤ i → child.indices i = parent.indices i) ∧
      (∀ i, 8 ≤ i → child.registers i = parent.registers i) ∧
      ticks ≤ 3*f.natDegree+11*((P-m)+(M-m))+275 := by
  dsimp only
  let P := f.natDegree+1
  let M := parent.indices 1501
  let m := P/2
  let a := P-m
  let prep := 2*((P-m)+(M-m))
  let C := 10000*(radix+1)
  have hP : 2 ≤ P := by dsimp [P];omega
  have hm : m ≤ f.natDegree := by dsimp [m,P];omega
  have size := NLAPolynomialRecursionBudget.first_child_size P hP
  have ha : a < P := size.2.2
  have rankChild : (highPart m f).natDegree+1 = a := by rw [highPart_natDegree];dsimp [a,P];omega
  have hpF : P ≤ parent.indices 1601 := by have h:=input.first_before;change parent.indices 1502+2*P ≤ parent.indices 1601 at h;omega
  have fB : parent.indices 1601 ≤ B := (Nat.le_add_right _ _).trans input.encoded_room
  have pB : P ≤ B := hpF.trans fB
  have hM : M ≤ P := input.second_count
  have firstBefore : parent.indices 1502+2*P ≤ parent.indices 1601 := input.first_before
  have secondBefore : parent.indices 1503+2*M ≤ parent.indices 1601 := input.second_before
  have prepBound : prep ≤ 4*P := by dsimp [prep];omega
  have localBound : prep ≤ C*P := prepBound.trans (Nat.mul_le_mul_right P (by dsimp [C];omega))
  have allocation : prep+C*a^2 ≤ C*P^2 := by
    simpa only [Nat.add_zero] using
      NLAPolynomialRecursionBudget.accumulated_arena_budget C P a 0 prep (C*a^2) 0 ha (by omega) (by omega)
        localBound le_rfl (by simp)
  have preparedRoom : parent.indices 1600+parent.indices 1601+prep ≤ parent.indices 1605 := by
    have h := input.arena_room
    change parent.indices 1600+parent.indices 1601+C*P^2 ≤ parent.indices 1605 at h
    omega
  have fDegree : f.degree < (P : WithBot ℕ) := degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self f.natDegree)
  obtain ⟨tc,vc,ec,sc,pcC,nC,mC,fC,gC,workC,frontC,zeroC,clearC,cursorC,wordsFC,wordsGC,naturalsC,scalarsC,memC,metaC,regC,costC⟩ :=
    NLAPolynomialFirstChildCall.callProgram_correct P M f g fDegree input.second_support {parent with pc := 0} rfl input.first_count rfl
      hDegree hWork input.first_before input.second_before (by
        change parent.indices 1600+parent.indices 1601+2*(P-m)+2*(M-m) ≤ parent.indices 1605+parent.indices 1590
        dsimp only [prep] at preparedRoom
        omega)
      input.first_words input.second_words
  dsimp only at nC mC fC gC workC frontC cursorC wordsFC wordsGC naturalsC scalarsC memC metaC regC costC
  let child := callResult radix 4 0 vc
  change child.indices 1500 = P-m at nC
  change child.indices 1501 = M-m at mC
  change child.indices 1502 = parent.indices 1601 at fC
  change child.indices 1503 = parent.indices 1601+2*(P-m) at gC
  have trace := execute_call radix 4 0 NLAPolynomialFirstChildCall.callProgram (by decide) rfl parent vc hpc tc ec sc
  have old (i : ℕ) (hi : 1600 ≤ i) (h1 : i ≠ 1601) (h6 : i ≠ 1606) (h10 : i ≠ 1610) (h11 : i ≠ 1611)
      (h12 : i ≠ 1612) (h13 : i ≠ 1613) (h14 : i ≠ 1614) (h16 : i ≠ 1616) : child.indices i = parent.indices i :=
    metaC i hi h1 h6 h10 h11 h12 h13 h14 h16
  have arenaC : child.indices 1600 = parent.indices 1600 := old 1600 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have stackC : child.indices 1605 = parent.indices 1605 := old 1605 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have frontierC : child.indices 1601 = parent.indices 1601+prep := frontC
  have childRoom : child.indices 1601+C*((highPart m f).natDegree+1)^2 ≤ parent.indices 1601+C*P^2 := by
    rw [frontierC]
    rw [rankChild]
    omega
  have childPC : child.pc = 0 := by change address radix 0 = 0;simp [address]
  have metadataBound (i : ℕ) (hi : i < 31) : parentMetadata parent m i ≤ B := by
    unfold parentMetadata
    split_ifs
    · omega
    · have h : m ≤ P := by dsimp [m];omega
      omega
    · by_cases hLow : i < 5
      · interval_cases i
        · change parent.indices 1500 ≤ B;rw [input.first_count];exact pB
        · exact hM.trans pB
        · change parent.indices 1502 ≤ B;omega
        · change parent.indices 1503 ≤ B;omega
        · change parent.indices 1504 ≤ B;rw [hWork];exact fB
      · by_cases hTen : i = 10
        · subst i;change parent.indices 1510 ≤ B;rw [hDegree];dsimp [P] at pB;omega
        · rw [hCleared (1500+i) (by omega) (by omega) (by omega)]
          exact Nat.zero_le _
  have childInputs : NodeInputs radix B (highPart m f) (highPart m g) child := by
    refine {
      pc := childPC
      first_nonzero := highPart_ne_zero m f input.first_nonzero hm
      degree_order := ?_
      first_count := ?_
      second_count := ?_
      second_support := ?_
      first_before := ?_
      second_before := ?_
      first_words := ?_
      second_words := ?_
      arena_room := ?_
      encoded_room := ?_ }
    · simp only [highPart_natDegree]
      exact Nat.sub_le_sub_right input.degree_order m
    · exact nC.trans rankChild.symm
    · rw [mC,rankChild]
      exact Nat.sub_le_sub_right hM m
    · rw [mC]
      exact NLAPolynomialHighPartMachine.highPart_degree_lt M m g input.second_support
    · rw [fC,frontierC,rankChild]
      dsimp [prep,a]
      omega
    · rw [gC,frontierC,mC]
      dsimp [prep]
      omega
    · intro i hi
      rw [arenaC,fC]
      exact wordsFC i (by rw [rankChild] at hi;exact hi)
    · intro i hi
      rw [arenaC,gC]
      have e := wordsGC i (by rw [mC] at hi;exact hi)
      change readComplex vc.memory (parent.indices 1600+parent.indices 1601+2*(P-m)) i = (highPart m g).coeff i at e
      change readComplex vc.memory (parent.indices 1600+(parent.indices 1601+2*(P-m))) i = (highPart m g).coeff i
      rw [←Nat.add_assoc]
      exact e
    · rw [arenaC,stackC]
      have h := Nat.add_le_add_left childRoom (parent.indices 1600)
      have h' : parent.indices 1600+child.indices 1601+C*((highPart m f).natDegree+1)^2 ≤
          parent.indices 1600+parent.indices 1601+C*P^2 := by simpa only [Nat.add_assoc] using h
      exact h'.trans input.arena_room
    · exact childRoom.trans input.encoded_room
  refine ⟨tc+1,child,trace,childInputs,?_,cursorC,arenaC,stackC,frontierC,metadataBound,naturalsC,scalarsC,?_,?_,regC,?_⟩
  · change (highPart m f).natDegree < f.natDegree
    have h : (highPart m f).natDegree+1 < f.natDegree+1 := by simpa only [rankChild] using ha
    omega
  · intro x hx hs
    exact memC x (by simpa only [Nat.mul_add,Nat.add_assoc] using hx) hs
  · intro i hi
    exact old i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · change tc ≤ 3*f.natDegree+11*((P-m)+(M-m))+274 at costC
    change tc+1 ≤ 3*f.natDegree+11*((P-m)+(M-m))+275
    omega

end NLAPolynomialHalfGcdFirstChildInputs
end
