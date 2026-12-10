module

public import SpectralRegularisation.Implementation.PositiveRadiusEnclosureMachineWork
public import SpectralRegularisation.Implementation.RootRadiusCostWork

@[expose] public section

noncomputable section

set_option maxRecDepth 8192

namespace NLAScalarRadiusEnclosureMachine

open DeterministicSpectralRegularisation NLAScalarIntegerPower
open NLAPositivePowerComparison NLARootRadiusNumerics NLARootRadiusEndpoints NLARootRadiusCost

/-- Ordinary inputs: paper precision140, dimension141, exponent145, power10,
    and workspace base125. The real exponent word and eta are computed here. -/
def enclosurePrefix : Program := [
  .indexLiteral 143 3 1,
  .indexAdd 140 140 143 2,
  .indexToReal 11 145 3,
  .indexToReal 0 140 4,
  .literal 5 (1/2) 5]

def comparisonBridge : Program := [.literal 17 1 28,.copy 12 210 29]
def zeroPrefix : Program := [.literal 13 0 177,.copy 14 210 178]

def comparisonAfter : Program := NLAPositiveRadiusEnclosureMachine.positiveProgram.map
  (relocateInstruction 56 (.indexLiteral 143 0 187)) ++ zeroPrefix ++
  NLARadiusEnlargementMachine.enlargementProgram.map (relocateInstruction 178 .halt)

def powerAfter : Program := comparisonBridge ++ compareProgram.map
  (relocateInstruction 29 (.branchLT 6 17 56 176)) ++ comparisonAfter

def enclosureProgram : Program := embedProgram enclosurePrefix powerProgram powerAfter (.copy 210 4 27)

def comparisonBefore : Program := enclosurePrefix ++ powerProgram.map
  (relocateInstruction 5 (.copy 210 4 27)) ++ comparisonBridge

def positiveBefore : Program := comparisonBefore ++ compareProgram.map
  (relocateInstruction 29 (.branchLT 6 17 56 176))

def enlargementBefore : Program := positiveBefore ++ NLAPositiveRadiusEnclosureMachine.positiveProgram.map
  (relocateInstruction 56 (.indexLiteral 143 0 187)) ++ zeroPrefix

theorem enclosurePrefix_length : enclosurePrefix.length = 5 := by decide
theorem comparisonBefore_length : comparisonBefore.length = 29 := by decide
theorem positiveBefore_length : positiveBefore.length = 56 := by decide
theorem enlargementBefore_length : enlargementBefore.length = 178 := by decide
theorem enclosureProgram_length : enclosureProgram.length = 188 := by decide

theorem enclosureProgram_as_comparison : enclosureProgram = embedProgram comparisonBefore compareProgram
    comparisonAfter (.branchLT 6 17 56 176) := by rfl

theorem enclosureProgram_as_positive : enclosureProgram =
    embedProgram positiveBefore NLAPositiveRadiusEnclosureMachine.positiveProgram
      (zeroPrefix ++ NLARadiusEnlargementMachine.enlargementProgram.map (relocateInstruction 178 .halt))
      (.indexLiteral 143 0 187) := by rfl

theorem enclosureProgram_as_enlargement : enclosureProgram =
    embedProgram enlargementBefore NLARadiusEnlargementMachine.enlargementProgram [] .halt := by rfl

theorem enclosureProgram_halt : enclosureProgram[187]? = some .halt := by rfl

def etaReady (s : MachineState) : MachineState :=
  {s with
    pc := 5
    indices := Function.update (Function.update s.indices 143 3) 140 (s.indices 140+3)
    registers := Function.update (Function.update (Function.update s.registers 11 (s.indices 145 : ℝ))
      0 ((s.indices 140+3 : ℕ) : ℝ)) 5 (1/2)}

theorem etaReady_execute (s : MachineState) (hpc : s.pc = 0) :
    execute enclosureProgram 5 s = some (etaReady s) := by
  simp [execute,step,enclosureProgram,enclosurePrefix,embedProgram,hpc,etaReady]

def comparisonReady (s : MachineState) : MachineState :=
  {s with
    pc := 29
    registers := Function.update (Function.update (Function.update s.registers 210 (s.registers 4)) 17 1)
      12 (s.registers 4)}

theorem comparisonReady_execute (s : MachineState) (hpc : s.pc = 26)
    (hFetch : enclosureProgram[s.pc]? = some (.copy 210 4 27)) :
    execute enclosureProgram 3 s = some (comparisonReady s) := by
  let started : MachineState := {s with pc := 27,registers := Function.update s.registers 210 (s.registers 4)}
  have hFirst : execute enclosureProgram 1 s = some started := by simp [execute,step,hFetch,started]
  have hRest : execute enclosureProgram 2 started = some (comparisonReady s) := by
    simp [execute,step,enclosureProgram,embedProgram,List.getElem?_append,
      enclosurePrefix_length,powerProgram_length,powerAfter,comparisonBridge,started,comparisonReady]
  rw [show 3 = 1+2 by decide,execute_add,hFirst,Option.bind_some]
  exact hRest

theorem threshold_branch_execute (p B : ℕ) (hp : 0 < p) (q : ℝ) (hq : 0 ≤ q)
    (s : MachineState) (hFetch : enclosureProgram[s.pc]? = some (.branchLT 6 17 56 176))
    (hOne : s.registers 17 = 1) (hEta : s.registers 12 = threshold B) (hA : s.registers 10 = q^p)
    (hFlag : s.registers 6 = (if s.registers 12^p < s.registers 10 then 0 else 1)) :
    execute enclosureProgram 1 s = some {s with pc := if q ≤ threshold B then 176 else 56} := by
  have hEtaPos : 0 < threshold B := pow_pos (by norm_num) _
  by_cases h : q ≤ threshold B
  · have hPow := (pow_le_pow_iff_left₀ hq hEtaPos.le (Nat.ne_of_gt hp)).mpr h
    have hFlag' : s.registers 6 = 1 := by rw [hFlag,hEta,hA,if_neg (not_lt.mpr hPow)]
    simp [execute,step,hFetch,hOne,hFlag',h]
  · have hPow : threshold B^p < q^p := by
      apply lt_of_not_ge
      intro hn
      exact h ((pow_le_pow_iff_left₀ hq hEtaPos.le (Nat.ne_of_gt hp)).mp hn)
    have hFlag' : s.registers 6 = 0 := by rw [hFlag,hEta,hA,if_pos hPow]
    simp [execute,step,hFetch,hOne,hFlag',h]

def zeroReady (s : MachineState) : MachineState :=
  {s with pc := 178,registers := Function.update (Function.update s.registers 13 0) 14 (s.registers 210)}

theorem zeroReady_execute (s : MachineState) (hpc : s.pc = 176) :
    execute enclosureProgram 2 s = some (zeroReady s) := by
  rw [enclosureProgram_as_positive]
  simp [execute,step,embedProgram,List.getElem?_append,positiveBefore_length,
    NLAPositiveRadiusEnclosureMachine.positiveProgram_length,zeroPrefix,hpc,zeroReady]

/-- Complete scalar enclosure from ordinary paper precision, m, p and A=q^p.
    The analytic q is not stored or read. Both branches, exponent conversion,
    exact eta, depth discovery, comparisons, padding and all frames are charged. -/
theorem enclosureProgram_correct (p m B base : ℕ) (hp : 0 < p) (hm : 2 ≤ m) (q : ℝ)
    (hq : 0 ≤ q) (hCap : q ≤ 64) (initial : MachineState) (hpc : initial.pc = 0)
    (hB : initial.indices 140 = B) (hM : initial.indices 141 = m) (hExponent : initial.indices 145 = p)
    (hBase : initial.indices 125 = base) (hA : initial.registers 10 = q^p) :
    ∃ steps final, execute enclosureProgram steps initial = some final ∧ Halted enclosureProgram final ∧
      final.pc = 187 ∧ final.registers 13 = (endpoints m B q).1 ∧
      final.registers 14 = (endpoints m B q).2 ∧
      (∀ a, a < base ∨ base+(Nat.clog 2 (B+9)+1) ≤ a → final.memory a = initial.memory a) ∧
      (∀ i, 144 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 225 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ scalarCost p m B := by
  have hStart := etaReady_execute initial hpc
  obtain ⟨tp,e,hPRun,hPStop,hPPc,hCostP,hEta,hPQ,hPFuel,hPR0,hPR1,hPMem,hPIx,hPReg⟩ :=
    powerProgram_in_caller enclosurePrefix powerAfter (.copy 210 4 27) (B+3) (etaReady initial)
      rfl (by simp [etaReady,hB])
  change execute enclosureProgram tp (etaReady initial) = some e at hPRun
  change enclosureProgram[e.pc]? = some (.copy 210 4 27) at hPStop
  have hPPc26 : e.pc = 26 := by simpa [enclosurePrefix_length] using hPPc
  have hPrepare := comparisonReady_execute e hPPc26 hPStop
  have hEta' : e.registers 4 = threshold B := by simpa [etaReady,threshold] using hEta
  have hWordP : (comparisonReady e).registers 11 = (p : ℝ) := by
    simpa [comparisonReady,etaReady,hExponent] using hPReg 11 (by omega)
  obtain ⟨tc,c,hCRun,hCStop,hCPc,hCPower,hFlag,hCMem,hCIx,hCReg,hCostC⟩ :=
    compareProgram_in_caller comparisonBefore comparisonAfter (.branchLT 6 17 56 176) p
      (comparisonReady e) (by simp [comparisonReady,comparisonBefore_length]) hWordP
  rw [← enclosureProgram_as_comparison] at hCRun hCStop
  have hCPc55 : c.pc = 55 := by simpa [comparisonBefore_length] using hCPc
  have hSameRegister (i : ℕ) (hi : 7 ≤ i) (hi210 : i ≠ 210) (hi17 : i ≠ 17) (hi12 : i ≠ 12) :
      c.registers i = (etaReady initial).registers i := by
    rw [hCReg i hi]
    simp only [comparisonReady,Function.update_of_ne hi12,Function.update_of_ne hi17,Function.update_of_ne hi210]
    exact hPReg i (by omega)
  have hCEta : c.registers 210 = threshold B := by
    simpa [comparisonReady] using (hCReg 210 (by omega)).trans hEta'
  have hCBase : c.registers 12 = threshold B := by
    simpa [comparisonReady] using (hCReg 12 (by omega)).trans hEta'
  have hCOne : c.registers 17 = 1 := by simpa [comparisonReady] using hCReg 17 (by omega)
  have hCA : c.registers 10 = q^p := by
    simpa [etaReady] using (hSameRegister 10 (by omega) (by omega) (by omega) (by omega)).trans hA
  have hCP : c.registers 11 = (p : ℝ) := by
    simpa [etaReady,hExponent] using hSameRegister 11 (by omega) (by omega) (by omega) (by omega)
  have hCFlag : c.registers 6 = (if c.registers 12^p < c.registers 10 then 0 else 1) := by
    rw [hCReg 12 (by omega),hCReg 10 (by omega)]
    exact hFlag
  have hGuard := threshold_branch_execute p B hp q hq c hCStop hCOne hCBase hCA hCFlag
  have hSameIndex (i : ℕ) (hi : 5 ≤ i) : c.indices i = (etaReady initial).indices i :=
    (hCIx i hi).trans (hPIx i hi)
  have hCM : c.indices 141 = m := by simpa [etaReady] using (hSameIndex 141 (by omega)).trans hM
  have hCB : c.indices 140 = B+3 := by simpa [etaReady,hB] using hSameIndex 140 (by omega)
  have hCBaseIndex : c.indices 125 = base := by simpa [etaReady] using (hSameIndex 125 (by omega)).trans hBase
  have hMemory : c.memory = initial.memory := hCMem.trans hPMem
  have hHighIndex (i : ℕ) (hi : 144 ≤ i) : c.indices i = initial.indices i := by
    simpa [etaReady,Function.update_of_ne (by omega : i ≠ 140),
      Function.update_of_ne (by omega : i ≠ 143)] using hSameIndex i (by omega)
  have hHighRegister (i : ℕ) (hi : 225 ≤ i) : c.registers i = initial.registers i := by
    simpa [etaReady,Function.update_of_ne (by omega : i ≠ 0),Function.update_of_ne (by omega : i ≠ 5),
      Function.update_of_ne (by omega : i ≠ 11)] using
      hSameRegister i (by omega) (by omega) (by omega) (by omega)
  have hCostP' : tp ≤ 13*Nat.clog 2 (B+4)+10 := by
    simpa only [show B+3+1 = B+4 by omega] using hCostP
  by_cases h : q ≤ threshold B
  · have hSelected : execute enclosureProgram 1 c = some {c with pc := 176} := by simpa [h] using hGuard
    have hZero := zeroReady_execute {c with pc := 176} rfl
    obtain ⟨final,hERun,hEStop,hEPc,hEL,hEU,hEρ,hEβ,hEMem,hEIx,hEReg⟩ :=
      NLARadiusEnlargementMachine.enlargementProgram_in_caller enlargementBefore [] .halt m hm
        (zeroReady {c with pc := 176}) (by simp [zeroReady,enlargementBefore_length]) hCM
    rw [← enclosureProgram_as_enlargement] at hERun hEStop
    have hTrace : execute enclosureProgram (5+tp+3+tc+1+2+9) initial = some final := by
      rw [execute_add,execute_add,execute_add,execute_add,execute_add,execute_add,
        hStart,Option.bind_some,hPRun,Option.bind_some,hPrepare,Option.bind_some,hCRun,Option.bind_some,
        hSelected,Option.bind_some,hZero,Option.bind_some]
      exact hERun
    refine ⟨5+tp+3+tc+1+2+9,final,hTrace,hEStop,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [enlargementBefore_length] using hEPc
    · simpa [zeroReady,endpoints,h] using hEL
    · simpa [zeroReady,endpoints,h,hCEta,mul_comm] using hEU
    · intro a ha
      exact (congrFun hEMem a).trans (congrFun hMemory a)
    · intro i hi
      exact (congrFun hEIx i).trans (hHighIndex i hi)
    · intro i hi
      have hKeep : final.registers i = c.registers i := by
        simpa [zeroReady,Function.update_of_ne (by omega : i ≠ 13),
          Function.update_of_ne (by omega : i ≠ 14)] using hEReg i (by simp; omega)
      exact hKeep.trans (hHighRegister i hi)
    · have hPositive : 45 ≤ positiveCost p m B := by unfold positiveCost; omega
      unfold scalarCost
      omega
  · have hSelected : execute enclosureProgram 1 c = some {c with pc := 56} := by simpa [h] using hGuard
    obtain ⟨ts,stopped,hSRun,hSStop,hSPc,hSL,hSU,hSMem,hSIx,hSReg,hCostS⟩ :=
      NLAPositiveRadiusEnclosureMachine.positiveProgram_in_caller positiveBefore
        (zeroPrefix ++ NLARadiusEnlargementMachine.enlargementProgram.map (relocateInstruction 178 .halt))
        (.indexLiteral 143 0 187) p m B base hp hm q (lt_of_not_ge h) hCap {c with pc := 56}
        (by simp [positiveBefore_length]) hCB hCM hCBaseIndex hCP hCA
    rw [← enclosureProgram_as_positive] at hSRun hSStop
    let final : MachineState := {stopped with pc := 187,indices := Function.update stopped.indices 143 0}
    have hJump : execute enclosureProgram 1 stopped = some final := by simp [execute,step,hSStop,final]
    have hTrace : execute enclosureProgram (5+tp+3+tc+1+ts+1) initial = some final := by
      rw [execute_add,execute_add,execute_add,execute_add,execute_add,execute_add,
        hStart,Option.bind_some,hPRun,Option.bind_some,hPrepare,Option.bind_some,hCRun,Option.bind_some,
        hSelected,Option.bind_some,hSRun,Option.bind_some]
      exact hJump
    refine ⟨5+tp+3+tc+1+ts+1,final,hTrace,?_,rfl,hSL,hSU,?_,?_,?_,?_⟩
    · simpa [Halted,final] using enclosureProgram_halt
    · intro a ha
      exact (hSMem a ha).trans (congrFun hMemory a)
    · intro i hi
      simp only [final,Function.update_of_ne (by omega : i ≠ 143)]
      exact (hSIx i hi).trans (hHighIndex i hi)
    · intro i hi
      exact (hSReg i hi).trans (hHighRegister i hi)
    · change ts ≤ positiveCost p m B at hCostS
      unfold scalarCost
      omega

theorem enclosureProgram_in_caller (before after : Program) (stop : Instruction)
    (p m B base : ℕ) (hp : 0 < p) (hm : 2 ≤ m) (q : ℝ) (hq : 0 ≤ q) (hCap : q ≤ 64)
    (initial : MachineState) (hpc : initial.pc = before.length) (hB : initial.indices 140 = B)
    (hM : initial.indices 141 = m) (hExponent : initial.indices 145 = p)
    (hBase : initial.indices 125 = base) (hA : initial.registers 10 = q^p) :
    ∃ steps final, execute (embedProgram before enclosureProgram after stop) steps initial = some final ∧
      (embedProgram before enclosureProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+187 ∧ final.registers 13 = (endpoints m B q).1 ∧
      final.registers 14 = (endpoints m B q).2 ∧
      (∀ a, a < base ∨ base+(Nat.clog 2 (B+9)+1) ≤ a → final.memory a = initial.memory a) ∧
      (∀ i, 144 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 225 ≤ i → final.registers i = initial.registers i) ∧ steps ≤ scalarCost p m B := by
  obtain ⟨t,final,hRun,hHalt,hPc,hL,hU,hMem,hIx,hReg,ht⟩ :=
    enclosureProgram_correct p m B base hp hm q hq hCap {initial with pc := 0} rfl hB hM hExponent hBase hA
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,← hpc]
  have hAll := embedProgram_execute before enclosureProgram after stop t {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨t,relocateState before.length final,hAll,
    embedProgram_halt_target before enclosureProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hL,hU,hMem,hIx,hReg,ht⟩

/-- All numerical conclusions of the scalar enclosure stage, including the
    source's small-radius zero rule, concern the actually stored output words. -/
theorem enclosureProgram_enclosure (p m B base : ℕ) (hp : 0 < p) (hm : 2 ≤ m) (q r : ℝ)
    (hq : 0 ≤ q) (hCap : q ≤ 64) (hr : 0 ≤ r)
    (hLower : q/(1+relativeRadiusError m) ≤ r) (hUpper : r ≤ q*(1+relativeRadiusError m))
    (initial : MachineState) (hpc : initial.pc = 0) (hB : initial.indices 140 = B)
    (hM : initial.indices 141 = m) (hExponent : initial.indices 145 = p)
    (hBase : initial.indices 125 = base) (hA : initial.registers 10 = q^p) :
    ∃ steps final, execute enclosureProgram steps initial = some final ∧ Halted enclosureProgram final ∧
      final.registers 13 ≤ r ∧ r ≤ final.registers 14 ∧
      ((final.registers 13 = 0 ∧ final.registers 14 = (1+relativeRadiusError m)*threshold B) ∨
        (0 < final.registers 13 ∧ final.registers 14/final.registers 13 ≤ 1+4*relativeRadiusError m)) ∧
      (r < threshold B/(1+relativeRadiusError m) → final.registers 13 = 0) ∧
      (∀ a, a < base ∨ base+(Nat.clog 2 (B+9)+1) ≤ a → final.memory a = initial.memory a) ∧
      steps ≤ scalarCost p m B := by
  obtain ⟨t,final,hRun,hHalt,hPc,hL,hU,hMem,hIx,hReg,ht⟩ :=
    enclosureProgram_correct p m B base hp hm q hq hCap initial hpc hB hM hExponent hBase hA
  have hBounds := endpoints_enclose m B hm q r hr hCap hLower hUpper
  have hAlternative :
      ((endpoints m B q).1 = 0 ∧ (endpoints m B q).2 = (1+relativeRadiusError m)*threshold B) ∨
      (0 < (endpoints m B q).1 ∧ (endpoints m B q).2/(endpoints m B q).1 ≤ 1+4*relativeRadiusError m) := by
    by_cases h : q ≤ threshold B
    · left; simp [endpoints,h]
    · exact Or.inr (positive_endpoints_width m B hm q (lt_of_not_ge h) hCap)
  refine ⟨t,final,hRun,hHalt,by simpa only [hL] using hBounds.1,
    by simpa only [hU] using hBounds.2,by simpa only [hL,hU] using hAlternative,?_,hMem,ht⟩
  intro hSmall
  have hZero := congrArg Prod.fst (zero_of_small_true_radius m B hm q r hLower hSmall)
  exact hL.trans hZero

/-- Source edge p=2*k*N: an explicit actual instruction bound polynomial in
    the two logarithms. This does not include construction of the hull/Graeffe data. -/
theorem enclosureProgram_edge_polylog (m B k N base : ℕ) (hm : 2 ≤ m) (hk : k ≤ m)
    (hN : N < 2^39*m^3) (hp : 0 < 2*k*N) (q : ℝ) (hq : 0 ≤ q) (hCap : q ≤ 64)
    (initial : MachineState) (hpc : initial.pc = 0) (hB : initial.indices 140 = B)
    (hM : initial.indices 141 = m) (hExponent : initial.indices 145 = 2*k*N)
    (hBase : initial.indices 125 = base) (hA : initial.registers 10 = q^(2*k*N)) :
    ∃ steps final, execute enclosureProgram steps initial = some final ∧ Halted enclosureProgram final ∧
      final.registers 13 = (endpoints m B q).1 ∧ final.registers 14 = (endpoints m B q).2 ∧
      steps ≤ 26000*(Nat.clog 2 m+Nat.clog 2 (B+2)+1)^2 := by
  obtain ⟨t,final,hRun,hHalt,hPc,hL,hU,hMem,hIx,hReg,ht⟩ :=
    enclosureProgram_correct (2*k*N) m B base hp hm q hq hCap initial hpc hB hM hExponent hBase hA
  exact ⟨t,final,hRun,hHalt,hL,hU,ht.trans (edge_scalarCost_log_bound m B k N hm hk hN)⟩

end NLAScalarRadiusEnclosureMachine

end
