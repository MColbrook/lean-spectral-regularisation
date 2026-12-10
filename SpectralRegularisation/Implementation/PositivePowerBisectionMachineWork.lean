module

public import SpectralRegularisation.Implementation.PositivePowerComparisonWork
public import SpectralRegularisation.Implementation.PositiveRootBisectionWork

@[expose] public section

noncomputable section

set_option maxRecDepth 8192

namespace NLAPositivePowerBisectionMachine

open DeterministicSpectralRegularisation NLAScalarIntegerPower
open NLAPositivePowerComparison NLAPositiveRootBisection

def bisectionPrefix : Program := [
  .indexLiteral 101 0 1,
  .indexLiteral 102 1 2,
  .literal 15 (1/2) 3,
  .literal 17 1 4,
  .indexBranchLT 101 100 5 37,
  .add 12 13 14 6,
  .mul 12 12 15 7]

def bisectionAfter : Program := [
  .copy 13 12 36,
  .copy 14 12 36,
  .indexAdd 101 101 102 4,
  .halt]

def bisectionProgram : Program :=
  embedProgram bisectionPrefix compareProgram bisectionAfter (.branchLT 6 17 34 35)

theorem bisectionProgram_length : bisectionProgram.length = 38 := by decide

def readyState (s : MachineState) : MachineState :=
  {s with
    pc := 4
    indices := Function.update (Function.update s.indices 101 0) 102 1
    registers := Function.update (Function.update s.registers 15 (1/2)) 17 1}

theorem readyState_execute (s : MachineState) (hpc : s.pc = 0) :
    execute bisectionProgram 4 s = some (readyState s) := by
  simp [execute,step,bisectionProgram,bisectionPrefix,embedProgram,hpc,readyState]

def midpointState (s : MachineState) : MachineState :=
  {s with
    pc := 7
    registers := Function.update s.registers 12 ((s.registers 13+s.registers 14)/2)}

theorem midpointState_execute (s : MachineState) (hpc : s.pc = 5)
    (hHalf : s.registers 15 = 1/2) :
    execute bisectionProgram 2 s = some (midpointState s) := by
  simp [execute,step,bisectionProgram,bisectionPrefix,embedProgram,hpc,midpointState,hHalf,
    div_eq_mul_inv]

/-- A ghost-root description of the two actual copy instructions. The root
    is used only to prove that the executed power flag chooses this branch. -/
def intervalUpdated (r : ℝ) (s : MachineState) : MachineState := by
  classical
  exact if r ≤ s.registers 12 then
    {s with pc := 36, registers := Function.update s.registers 14 (s.registers 12)}
  else {s with pc := 36, registers := Function.update s.registers 13 (s.registers 12)}

theorem intervalUpdated_execute (p : ℕ) (hp : 0 < p) (r : ℝ) (s : MachineState)
    (hpc : s.pc = 33) (hOne : s.registers 17 = 1)
    (hRoot : 0 ≤ r) (hMid : 0 ≤ s.registers 12) (hA : s.registers 10 = r^p)
    (hFlag : s.registers 6 = (if s.registers 12 ^ p < s.registers 10 then 0 else 1)) :
    execute bisectionProgram 2 s = some (intervalUpdated r s) := by
  by_cases h : r ≤ s.registers 12
  · have hPow := (pow_le_pow_iff_left₀ hRoot hMid (Nat.ne_of_gt hp)).mpr h
    have hFlag' : s.registers 6 = 1 := by
      rw [hFlag,hA,if_neg (not_lt.mpr hPow)]
    simp [execute,step,bisectionProgram,bisectionPrefix,bisectionAfter,compareProgram,
      comparePrefix,compareAfter,powerProgram,embedProgram,relocateInstruction,hpc,hOne,
      hFlag',intervalUpdated,h]
  · have hPow : s.registers 12 ^ p < r^p := by
      apply lt_of_not_ge
      intro hn
      exact h ((pow_le_pow_iff_left₀ hRoot hMid (Nat.ne_of_gt hp)).mp hn)
    have hFlag' : s.registers 6 = 0 := by rw [hFlag,hA,if_pos hPow]
    simp [execute,step,bisectionProgram,bisectionPrefix,bisectionAfter,compareProgram,
      comparePrefix,compareAfter,powerProgram,embedProgram,relocateInstruction,hpc,hOne,
      hFlag',intervalUpdated,h]

theorem intervalUpdated_frames (r : ℝ) (s : MachineState) :
    (intervalUpdated r s).pc = 36 ∧ (intervalUpdated r s).memory = s.memory ∧
      (intervalUpdated r s).indices = s.indices ∧
      ∀ i, i ≠ 13 → i ≠ 14 → (intervalUpdated r s).registers i = s.registers i := by
  by_cases h : r ≤ s.registers 12 <;> simp [intervalUpdated,h]
  all_goals intro i h13 h14; simp [h13,h14]

theorem bisection_body_correct (p : ℕ) (hp : 0 < p) (r : ℝ) (s : MachineState)
    (hpc : s.pc = 5) (hP : s.registers 11 = (p : ℝ)) (hA : s.registers 10 = r^p)
    (hHalf : s.registers 15 = 1/2) (hOne : s.registers 17 = 1)
    (hRoot : 0 ≤ r) (hLower : 0 ≤ s.registers 13) (hLU : s.registers 13 ≤ s.registers 14) :
    ∃ steps final, execute bisectionProgram steps s = some final ∧ final.pc = 36 ∧
      (final.registers 13,final.registers 14) = bisectPoint r 1 (s.registers 13) (s.registers 14) ∧
      final.memory = s.memory ∧ (∀ i, 5 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 7 ≤ i → i ≠ 12 → i ≠ 13 → i ≠ 14 → final.registers i = s.registers i) ∧
      steps ≤ 13*Nat.clog 2 (p+1)+18 := by
  have hMid := midpointState_execute s hpc hHalf
  obtain ⟨t,compared,he,hStop,hPc,hPower,hFlag,hMemory,hIndices,hRegisters,ht⟩ :=
    compareProgram_in_caller bisectionPrefix bisectionAfter (.branchLT 6 17 34 35) p
      (midpointState s) rfl (by simpa [midpointState] using hP)
  change execute bisectionProgram t (midpointState s) = some compared at he
  have hPc33 : compared.pc = 33 := by simpa [bisectionPrefix] using hPc
  have hSame (i : ℕ) (hi : 7 ≤ i) (hi12 : i ≠ 12) : compared.registers i = s.registers i := by
    rw [hRegisters i hi]
    simp [midpointState,Function.update_of_ne hi12]
  have hC12 : compared.registers 12 = (s.registers 13+s.registers 14)/2 := by
    simpa [midpointState] using hRegisters 12 (by omega)
  have hFlagC : compared.registers 6 =
      (if compared.registers 12 ^ p < compared.registers 10 then 0 else 1) := by
    rw [hC12,hSame 10 (by omega) (by omega)]
    simpa [midpointState] using hFlag
  have hUpdate := intervalUpdated_execute p hp r compared hPc33
    ((hSame 17 (by omega) (by omega)).trans hOne) hRoot
    (by rw [hC12]; linarith) ((hSame 10 (by omega) (by omega)).trans hA) hFlagC
  have hFrames := intervalUpdated_frames r compared
  have hTrace : execute bisectionProgram (2+t+2) s = some (intervalUpdated r compared) := by
    rw [execute_add,execute_add,hMid,Option.bind_some,he,Option.bind_some]
    exact hUpdate
  refine ⟨2+t+2,intervalUpdated r compared,hTrace,hFrames.1,?_,hFrames.2.1.trans hMemory,
    ?_,?_,by omega⟩
  · by_cases h : r ≤ (s.registers 13+s.registers 14)/2 <;>
      simp [intervalUpdated,hC12,hSame 13 (by omega) (by omega),
        hSame 14 (by omega) (by omega),bisectPoint,h]
  · intro i hi
    rw [congrFun hFrames.2.2.1 i,hIndices i hi]
    rfl
  · intro i hi hi12 hi13 hi14
    exact (hFrames.2.2.2 i hi13 hi14).trans (hSame i hi hi12)

def incrementedState (s : MachineState) : MachineState :=
  {s with
    pc := 4
    indices := Function.update s.indices 101 (s.indices 101+1)}

theorem incrementedState_execute (s : MachineState) (hpc : s.pc = 36)
    (hOne : s.indices 102 = 1) :
    execute bisectionProgram 1 s = some (incrementedState s) := by
  simp [execute,step,bisectionProgram,bisectionPrefix,bisectionAfter,compareProgram,
    comparePrefix,compareAfter,powerProgram,embedProgram,relocateInstruction,hpc,hOne,incrementedState]

theorem bisectPoint_succ_split (r : ℝ) (k : ℕ) (l u : ℝ) :
    bisectPoint r (k+1) l u =
      bisectPoint r k (bisectPoint r 1 l u).1 (bisectPoint r 1 l u).2 := by
  by_cases h : r ≤ (l+u)/2 <;> simp [bisectPoint,h]

theorem bisection_loop (p : ℕ) (hp : 0 < p) (r : ℝ) (hRoot : 0 ≤ r)
    (K remaining j : ℕ) (s : MachineState) (hCount : j+remaining = K)
    (hpc : s.pc = 4) (hCounter : s.indices 101 = j) (hBound : s.indices 100 = K)
    (hOne : s.indices 102 = 1) (hP : s.registers 11 = (p : ℝ))
    (hA : s.registers 10 = r^p) (hHalf : s.registers 15 = 1/2) (hRealOne : s.registers 17 = 1)
    (hLower : 0 < s.registers 13) (hl : s.registers 13 ≤ r) (hu : r ≤ s.registers 14) :
    ∃ steps final, execute bisectionProgram steps s = some final ∧ final.pc = 37 ∧
      final.registers 13 = (bisectPoint r remaining (s.registers 13) (s.registers 14)).1 ∧
      final.registers 14 = (bisectPoint r remaining (s.registers 13) (s.registers 14)).2 ∧
      final.memory = s.memory ∧ final.indices 100 = K ∧ final.indices 101 = K ∧
      final.indices 102 = 1 ∧ (∀ i, 103 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 18 ≤ i → final.registers i = s.registers i) ∧
      steps ≤ remaining*(13*Nat.clog 2 (p+1)+20)+1 := by
  induction remaining generalizing j s with
  | zero =>
    have hj : j = K := by omega
    refine ⟨1,{s with pc := 37},?_,rfl,rfl,rfl,rfl,hBound,?_,hOne,?_,?_,by simp⟩
    · simp [execute,step,bisectionProgram,bisectionPrefix,embedProgram,hpc,hCounter,hBound,hj]
    · exact hCounter.trans hj
    · intro i hi; rfl
    · intro i hi; rfl
  | succ remaining ih =>
    have hj : j < K := by omega
    have hGuard : execute bisectionProgram 1 s = some {s with pc := 5} := by
      simp [execute,step,bisectionProgram,bisectionPrefix,embedProgram,hpc,hCounter,hBound,hj]
    obtain ⟨tb,b,hBody,hPcB,hPair,hMemB,hIdxB,hRegB,hCostB⟩ :=
      bisection_body_correct p hp r {s with pc := 5} rfl hP hA hHalf hRealOne hRoot hLower.le (hl.trans hu)
    have hBOne : b.indices 102 = 1 := (hIdxB 102 (by omega)).trans hOne
    have hBump := incrementedState_execute b hPcB hBOne
    have hNextCounter : (incrementedState b).indices 101 = j+1 := by
      simp [incrementedState,(hIdxB 101 (by omega)).trans hCounter]
    have hNextBound : (incrementedState b).indices 100 = K := by
      simpa [incrementedState] using (hIdxB 100 (by omega)).trans hBound
    have hNextOne : (incrementedState b).indices 102 = 1 := by simpa [incrementedState] using hBOne
    have hNextP : (incrementedState b).registers 11 = (p : ℝ) :=
      (hRegB 11 (by omega) (by omega) (by omega) (by omega)).trans hP
    have hNextA : (incrementedState b).registers 10 = r^p :=
      (hRegB 10 (by omega) (by omega) (by omega) (by omega)).trans hA
    have hNextHalf : (incrementedState b).registers 15 = 1/2 :=
      (hRegB 15 (by omega) (by omega) (by omega) (by omega)).trans hHalf
    have hNextRealOne : (incrementedState b).registers 17 = 1 :=
      (hRegB 17 (by omega) (by omega) (by omega) (by omega)).trans hRealOne
    have hBLower : b.registers 13 = (bisectPoint r 1 (s.registers 13) (s.registers 14)).1 :=
      congrArg Prod.fst hPair
    have hBUpper : b.registers 14 = (bisectPoint r 1 (s.registers 13) (s.registers 14)).2 :=
      congrArg Prod.snd hPair
    have hRange := bisectPoint_range r 1 (s.registers 13) (s.registers 14) (hl.trans hu)
    have hEncloses := bisectPoint_encloses r 1 (s.registers 13) (s.registers 14) hl hu
    have hNextLower : 0 < (incrementedState b).registers 13 := by
      change 0 < b.registers 13
      rw [hBLower]
      exact hLower.trans_le hRange.1
    have hNextL : (incrementedState b).registers 13 ≤ r := by
      change b.registers 13 ≤ r
      rw [hBLower]
      exact hEncloses.1
    have hNextU : r ≤ (incrementedState b).registers 14 := by
      change r ≤ b.registers 14
      rw [hBUpper]
      exact hEncloses.2
    obtain ⟨tr,final,hRest,hPcFinal,hLFinal,hUFinal,hMemFinal,hBoundFinal,hCounterFinal,
        hOneFinal,hIdxFinal,hRegFinal,hCostFinal⟩ :=
      ih (j+1) (incrementedState b) (by omega) rfl hNextCounter hNextBound hNextOne
        hNextP hNextA hNextHalf hNextRealOne hNextLower hNextL hNextU
    have hTrace : execute bisectionProgram (1+tb+1+tr) s = some final := by
      rw [execute_add,execute_add,execute_add,hGuard,Option.bind_some,hBody,Option.bind_some,
        hBump,Option.bind_some]
      exact hRest
    have hL' : final.registers 13 =
        (bisectPoint r (remaining+1) (s.registers 13) (s.registers 14)).1 := by
      change final.registers 13 = (bisectPoint r remaining (b.registers 13) (b.registers 14)).1 at hLFinal
      rw [hBLower,hBUpper,← bisectPoint_succ_split] at hLFinal
      exact hLFinal
    have hU' : final.registers 14 =
        (bisectPoint r (remaining+1) (s.registers 13) (s.registers 14)).2 := by
      change final.registers 14 = (bisectPoint r remaining (b.registers 13) (b.registers 14)).2 at hUFinal
      rw [hBLower,hBUpper,← bisectPoint_succ_split] at hUFinal
      exact hUFinal
    refine ⟨1+tb+1+tr,final,hTrace,hPcFinal,hL',hU',hMemFinal.trans hMemB,
      hBoundFinal,hCounterFinal,hOneFinal,?_,?_,?_⟩
    · intro i hi
      rw [hIdxFinal i hi]
      change Function.update b.indices 101 (b.indices 101+1) i = s.indices i
      rw [Function.update_of_ne (by omega : i ≠ 101)]
      exact hIdxB i (by omega)
    · intro i hi
      exact (hRegFinal i hi).trans (hRegB i (by omega) (by omega) (by omega) (by omega))
    · let C := 13*Nat.clog 2 (p+1)+20
      have hBodyCost : 1+tb+1 ≤ C := by dsimp [C]; omega
      change tr ≤ remaining*C+1 at hCostFinal
      change 1+tb+1+tr ≤ (remaining+1)*C+1
      calc
        _ ≤ C+(remaining*C+1) := Nat.add_le_add hBodyCost hCostFinal
        _ = _ := by ring

/-- A single finite program performs all K bisections using ordinary field
    powers and comparisons. The root r is a proof parameter, never an input
    register, instruction, radical, logarithm, or supplied execution witness. -/
theorem bisectionProgram_correct (p K : ℕ) (hp : 0 < p) (r : ℝ) (hRoot : 0 ≤ r)
    (initial : MachineState) (hpc : initial.pc = 0) (hK : initial.indices 100 = K)
    (hP : initial.registers 11 = (p : ℝ)) (hA : initial.registers 10 = r^p)
    (hLower : 0 < initial.registers 13) (hl : initial.registers 13 ≤ r)
    (hu : r ≤ initial.registers 14) :
    ∃ steps final, execute bisectionProgram steps initial = some final ∧ Halted bisectionProgram final ∧
      final.pc = 37 ∧ final.registers 13 = (bisectPoint r K (initial.registers 13) (initial.registers 14)).1 ∧
      final.registers 14 = (bisectPoint r K (initial.registers 13) (initial.registers 14)).2 ∧
      final.memory = initial.memory ∧ final.indices 100 = K ∧ final.indices 101 = K ∧
      final.indices 102 = 1 ∧ (∀ i, 103 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 18 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ K*(13*Nat.clog 2 (p+1)+20)+5 := by
  obtain ⟨t,final,he,hPc,hL,hU,hMem,hBound,hCounter,hOne,hIdx,hReg,ht⟩ :=
    bisection_loop p hp r hRoot K K 0 (readyState initial) (by omega) rfl
      (by simp [readyState]) (by simpa [readyState] using hK) (by simp [readyState])
      (by simpa [readyState] using hP) (by simpa [readyState] using hA)
      (by simp [readyState]) (by simp [readyState])
      (by simpa [readyState] using hLower) (by simpa [readyState] using hl) (by simpa [readyState] using hu)
  have hTrace : execute bisectionProgram (4+t) initial = some final := by
    rw [execute_add,readyState_execute initial hpc,Option.bind_some]
    exact he
  refine ⟨4+t,final,hTrace,?_,hPc,?_,?_,hMem,hBound,hCounter,hOne,?_,?_,by omega⟩
  · simp [Halted,hPc,bisectionProgram,bisectionPrefix,bisectionAfter,compareProgram,
      comparePrefix,compareAfter,powerProgram,embedProgram,relocateInstruction]
  · simpa [readyState] using hL
  · simpa [readyState] using hU
  · intro i hi
    rw [hIdx i hi]
    simp [readyState,Function.update_of_ne (by omega : i ≠ 101),Function.update_of_ne (by omega : i ≠ 102)]
  · intro i hi
    rw [hReg i hi]
    simp [readyState,Function.update_of_ne (by omega : i ≠ 15),Function.update_of_ne (by omega : i ≠ 17)]

theorem bisectionProgram_enclosure (p K : ℕ) (hp : 0 < p) (r ε : ℝ) (hRoot : 0 ≤ r)
    (initial : MachineState) (hpc : initial.pc = 0) (hK : initial.indices 100 = K)
    (hP : initial.registers 11 = (p : ℝ)) (hA : initial.registers 10 = r^p)
    (hLower : 0 < initial.registers 13) (hl : initial.registers 13 ≤ r)
    (hu : r ≤ initial.registers 14) (hε : 0 ≤ ε)
    (hGrid : (initial.registers 14-initial.registers 13)/(2 : ℝ)^K ≤ ε*initial.registers 13) :
    ∃ steps final, execute bisectionProgram steps initial = some final ∧ Halted bisectionProgram final ∧
      0 < final.registers 13 ∧ final.registers 13 ≤ r ∧ r ≤ final.registers 14 ∧
      final.registers 14 ≤ (1+ε)*final.registers 13 ∧
      final.memory = initial.memory ∧
      (∀ i, 103 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 18 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ K*(13*Nat.clog 2 (p+1)+20)+5 := by
  obtain ⟨steps,final,he,hh,hPc,hL,hU,hm,hBound,hCount,hOne,hi,hr,ht⟩ :=
    bisectionProgram_correct p K hp r hRoot initial hpc hK hP hA hLower hl hu
  have hRange := bisectPoint_range r K (initial.registers 13) (initial.registers 14) (hl.trans hu)
  have hEncloses := bisectPoint_encloses r K (initial.registers 13) (initial.registers 14) hl hu
  have hRelative := bisectPoint_relative_width r K (initial.registers 13) (initial.registers 14)
    ε (hl.trans hu) hε hGrid
  refine ⟨steps,final,he,hh,?_,?_,?_,?_,hm,hi,hr,ht⟩
  · rw [hL]
    exact hLower.trans_le hRange.1
  · rw [hL]
    exact hEncloses.1
  · rw [hU]
    exact hEncloses.2
  · simpa only [hL,hU] using hRelative

theorem bisectionProgram_in_caller (before after : Program) (stop : Instruction)
    (p K : ℕ) (hp : 0 < p) (r : ℝ) (hRoot : 0 ≤ r)
    (initial : MachineState) (hpc : initial.pc = before.length) (hK : initial.indices 100 = K)
    (hP : initial.registers 11 = (p : ℝ)) (hA : initial.registers 10 = r^p)
    (hLower : 0 < initial.registers 13) (hl : initial.registers 13 ≤ r)
    (hu : r ≤ initial.registers 14) :
    ∃ steps final, execute (embedProgram before bisectionProgram after stop) steps initial = some final ∧
      (embedProgram before bisectionProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+37 ∧
      final.registers 13 = (bisectPoint r K (initial.registers 13) (initial.registers 14)).1 ∧
      final.registers 14 = (bisectPoint r K (initial.registers 13) (initial.registers 14)).2 ∧
      final.memory = initial.memory ∧ final.indices 100 = K ∧ final.indices 101 = K ∧
      final.indices 102 = 1 ∧ (∀ i, 103 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 18 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ K*(13*Nat.clog 2 (p+1)+20)+5 := by
  let source : MachineState := {initial with pc := 0}
  obtain ⟨steps,result,he,hh,hPc,hL,hU,hm,hBound,hCounter,hOne,hi,hr,ht⟩ :=
    bisectionProgram_correct p K hp r hRoot source rfl hK hP hA hLower hl hu
  have hSource : relocateState before.length source = initial := by
    cases initial
    simp_all only [source,relocateState,Nat.add_zero]
  refine ⟨steps,relocateState before.length result,?_,?_,?_,hL,hU,hm,hBound,hCounter,hOne,hi,hr,ht⟩
  · have h := embedProgram_execute before bisectionProgram after stop steps source result he
    rw [hSource] at h
    exact h
  · exact embedProgram_halt_target before bisectionProgram after stop result hh
  · change before.length+result.pc = _
    rw [hPc]

end NLAPositivePowerBisectionMachine

end
