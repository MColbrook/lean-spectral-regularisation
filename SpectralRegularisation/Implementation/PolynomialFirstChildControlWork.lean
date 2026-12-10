module

public import SpectralRegularisation.Implementation.PolynomialRecursionFrameMachineWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdPrepareWork

@[expose] public section

/-! A finite first-child call-entry segment for the balanced polynomial
controller. The preceding preparation computes the actual high parts. This
segment saves the parent, initializes all child frame metadata, and reaches
the caller's common recursive entry. It does not assume a child execution. -/

noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialFirstChildControl

open DeterministicSpectralRegularisation

def cacheCode : Program := [
  .indexLiteral 1606 0 1,.indexAdd 1610 1305 1606 2,.indexAdd 1611 1284 1606 3,
  .indexAdd 1612 1504 1606 4,.indexLiteral 1616 2 5,.indexMul 1613 1305 1616 6,
  .indexAdd 1613 1504 1613 7,.indexAdd 1614 1305 1284 8,
  .indexMul 1614 1614 1616 9,.indexAdd 1614 1504 1614 10,
  .indexAdd 1515 1283 1606 11,.indexLiteral 1506 1 12]

def clearStop : Instruction := .indexLiteral 1500 0 172
def clearTail : Program := [
  .indexLiteral 1500 0 172,
  .indexLiteral 1501 0 173,
  .indexLiteral 1502 0 174,
  .indexLiteral 1503 0 175,
  .indexLiteral 1504 0 176,
  .indexLiteral 1505 0 177,
  .indexLiteral 1506 0 178,
  .indexLiteral 1507 0 179,
  .indexLiteral 1508 0 180,
  .indexLiteral 1509 0 181,
  .indexLiteral 1510 0 182,
  .indexLiteral 1511 0 183,
  .indexLiteral 1512 0 184,
  .indexLiteral 1513 0 185,
  .indexLiteral 1514 0 186,
  .indexLiteral 1515 0 187,
  .indexLiteral 1516 0 188,
  .indexLiteral 1517 0 189,
  .indexLiteral 1518 0 190,
  .indexLiteral 1519 0 191,
  .indexLiteral 1520 0 192,
  .indexLiteral 1521 0 193,
  .indexLiteral 1522 0 194,
  .indexLiteral 1523 0 195,
  .indexLiteral 1524 0 196,
  .indexLiteral 1525 0 197,
  .indexLiteral 1526 0 198,
  .indexLiteral 1527 0 199,
  .indexLiteral 1528 0 200,
  .indexLiteral 1529 0 201,
  .indexLiteral 1530 0 202
  ]

def childTail : Program := [
  .indexAdd 1500 1610 1606 203,.indexAdd 1501 1611 1606 204,
  .indexAdd 1502 1612 1606 205,.indexAdd 1503 1613 1606 206,
  .indexAdd 1504 1614 1606 207,.halt]

def enterProgram : Program := embedProgram cacheCode (NLAPolynomialRecursionFrameMachine.pushProgram 31)
  (clearTail.drop 1++childTail) clearStop

def cached (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 1606 0
  let ix := Function.update ix 1610 (s.indices 1305)
  let ix := Function.update ix 1611 (s.indices 1284)
  let ix := Function.update ix 1612 (s.indices 1504)
  let ix := Function.update ix 1616 2
  let ix := Function.update ix 1613 (s.indices 1305*2)
  let ix := Function.update ix 1613 (s.indices 1504+s.indices 1305*2)
  let ix := Function.update ix 1614 (s.indices 1305+s.indices 1284)
  let ix := Function.update ix 1614 ((s.indices 1305+s.indices 1284)*2)
  let ix := Function.update ix 1614 (s.indices 1504+(s.indices 1305+s.indices 1284)*2)
  let ix := Function.update ix 1515 (s.indices 1283)
  {s with pc := 12,indices := Function.update ix 1506 1}

def cleared (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 1500 0
  let ix := Function.update ix 1501 0
  let ix := Function.update ix 1502 0
  let ix := Function.update ix 1503 0
  let ix := Function.update ix 1504 0
  let ix := Function.update ix 1505 0
  let ix := Function.update ix 1506 0
  let ix := Function.update ix 1507 0
  let ix := Function.update ix 1508 0
  let ix := Function.update ix 1509 0
  let ix := Function.update ix 1510 0
  let ix := Function.update ix 1511 0
  let ix := Function.update ix 1512 0
  let ix := Function.update ix 1513 0
  let ix := Function.update ix 1514 0
  let ix := Function.update ix 1515 0
  let ix := Function.update ix 1516 0
  let ix := Function.update ix 1517 0
  let ix := Function.update ix 1518 0
  let ix := Function.update ix 1519 0
  let ix := Function.update ix 1520 0
  let ix := Function.update ix 1521 0
  let ix := Function.update ix 1522 0
  let ix := Function.update ix 1523 0
  let ix := Function.update ix 1524 0
  let ix := Function.update ix 1525 0
  let ix := Function.update ix 1526 0
  let ix := Function.update ix 1527 0
  let ix := Function.update ix 1528 0
  let ix := Function.update ix 1529 0
  let ix := Function.update ix 1530 0
  {s with pc := 202,indices := ix}

def entered (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 1500 (s.indices 1610)
  let ix := Function.update ix 1501 (s.indices 1611)
  let ix := Function.update ix 1502 (s.indices 1612)
  let ix := Function.update ix 1503 (s.indices 1613)
  {s with pc := 207,indices := Function.update ix 1504 (s.indices 1614)}

theorem cacheCode_length : cacheCode.length = 12 := rfl
theorem clearTail_length : clearTail.length = 31 := rfl
theorem enterProgram_length : enterProgram.length = 208 := by
  simp [enterProgram,embedProgram,cacheCode_length,clearTail_length,childTail,
    NLAPolynomialRecursionFrameMachine.pushProgram_length]

theorem cached_execute (s : MachineState) (hpc : s.pc = 0) :
    execute enterProgram 12 s = some (cached s) := by
  simp [execute,step,enterProgram,embedProgram,cacheCode,cached,hpc]

theorem clearTail_instruction (i : ℕ) (hi : i < 30) : enterProgram[172+i]? = (clearTail.drop 1)[i]? := by
  have h := NLAResultantScalarFactorMachine.getElem_middle
    (cacheCode++(NLAPolynomialRecursionFrameMachine.pushProgram 31).map (relocateInstruction 12 clearStop))
    (clearTail.drop 1) childTail i (by simpa [clearTail] using hi)
  simpa [enterProgram,embedProgram,cacheCode_length,List.append_assoc,
    NLAPolynomialRecursionFrameMachine.pushProgram_length] using h

theorem childTail_instruction (i : ℕ) : enterProgram[202+i]? = childTail[i]? := by
  have hLength : (cacheCode++(NLAPolynomialRecursionFrameMachine.pushProgram 31).map
      (relocateInstruction 12 clearStop)++clearTail.drop 1).length = 202 := by
    simp [cacheCode_length,clearTail,NLAPolynomialRecursionFrameMachine.pushProgram_length]
  unfold enterProgram embedProgram
  simp only [cacheCode_length]
  rw [←List.append_assoc,List.getElem?_append_right (by rw [hLength];omega),hLength,Nat.add_sub_cancel_left]

def clearPrefix : ℕ → MachineState → MachineState
  | 0,s => s
  | j+1,s =>
      let v := clearPrefix j s
      {v with pc := 172+j,indices := Function.update v.indices (1500+j) 0}

theorem clearTail_next (i : ℕ) (hi : i < 30) :
    (clearTail.drop 1)[i]? = some (.indexLiteral (1501+i) 0 (173+i)) := by
  interval_cases i <;> rfl

theorem clearPrefix_execution (s : MachineState) (hFetch : enterProgram[s.pc]? = some clearStop) :
    ∀ j ≤ 31, execute enterProgram j s = some (clearPrefix j s) := by
  have lookup (j : ℕ) (hj : j < 31) :
      enterProgram[(clearPrefix j s).pc]? = some (.indexLiteral (1500+j) 0 (172+j)) := by
    cases j with
    | zero => simpa [clearPrefix,clearStop] using hFetch
    | succ j =>
      have h := clearTail_instruction j (by omega)
      rw [clearTail_next j (by omega)] at h
      simpa [clearPrefix,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
  intro j
  induction j with
  | zero => intro _;rfl
  | succ j ih =>
    intro hj
    have one : execute enterProgram 1 (clearPrefix j s) = some (clearPrefix (j+1) s) := by
      simp [execute,step,lookup j (by omega),clearPrefix]
    exact NLAScalarTrialSelector.execute_trans _ j 1 s _ _ (ih (by omega)) one

theorem cleared_execute (s : MachineState) (hFetch : enterProgram[s.pc]? = some clearStop) :
    execute enterProgram 31 s = some (cleared s) := by
  exact clearPrefix_execution s hFetch 31 (by decide)

theorem entered_execute (s : MachineState) (hpc : s.pc = 202) (hZero : s.indices 1606 = 0) :
    execute enterProgram 5 s = some (entered s) := by
  have h0 := childTail_instruction 0
  have h1 := childTail_instruction 1
  have h2 := childTail_instruction 2
  have h3 := childTail_instruction 3
  have h4 := childTail_instruction 4
  simp [execute,step,hpc,hZero,childTail,h0,h1,h2,h3,h4,entered]

theorem entered_halted (s : MachineState) : Halted enterProgram (entered s) := by
  have h := childTail_instruction 5
  simpa [Halted,entered,childTail] using h

theorem enterProgram_correct (initial : MachineState) (hpc : initial.pc = 0) :
    ∃ final, execute enterProgram 207 initial = some final ∧ Halted enterProgram final ∧ final.pc = 207 ∧
      final.indices 1500 = initial.indices 1305 ∧ final.indices 1501 = initial.indices 1284 ∧
      final.indices 1502 = initial.indices 1504 ∧
      final.indices 1503 = initial.indices 1504+initial.indices 1305*2 ∧
      final.indices 1504 = initial.indices 1504+(initial.indices 1305+initial.indices 1284)*2 ∧
      (∀ i, 5 ≤ i → i < 31 → final.indices (1500+i) = 0) ∧
      final.indices 1590 = initial.indices 1590+39 ∧
      (∀ i < 31, final.memory (initial.indices 1605+initial.indices 1590+i) = ((cached initial).indices (1500+i) : ℝ)) ∧
      (∀ i < 8, final.memory (initial.indices 1605+initial.indices 1590+31+i) = initial.registers (32+i)) ∧
      (∀ x, x < initial.indices 1605+initial.indices 1590 ∨
        initial.indices 1605+initial.indices 1590+39 ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1600 ≤ i → i ≠ 1606 → i ≠ 1610 → i ≠ 1611 → i ≠ 1612 → i ≠ 1613 → i ≠ 1614 → i ≠ 1616 →
        final.indices i = initial.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = initial.registers i) := by
  obtain ⟨v,ep,sp,pcP,cursorP,natP,realP,memP,ixP,regP⟩ :=
    NLAPolynomialRecursionFrameMachine.pushProgram_in_caller cacheCode (clearTail.drop 1++childTail) clearStop
      31 (by decide) (cached initial) (by simp [cached,cacheCode_length])
  change execute enterProgram 159 (cached initial) = some v at ep
  change enterProgram[v.pc]? = some clearStop at sp
  have zero : (cleared v).indices 1606 = 0 := by
    simpa [cleared,cached] using ixP 1606 (by decide)
  have e0 := NLAScalarTrialSelector.execute_trans _ 12 159 initial _ v (cached_execute initial hpc) ep
  have e1 := NLAScalarTrialSelector.execute_trans _ (12+159) 31 initial v _ e0 (cleared_execute v sp)
  have e2 := NLAScalarTrialSelector.execute_trans _ (12+159+31) 5 initial _ _ e1
    (entered_execute (cleared v) rfl zero)
  have cache (i : ℕ) (hi : 1600 ≤ i) : (cleared v).indices i = (cached initial).indices i := by
    simpa [cleared,show i ≠ 1500 by omega,show i ≠ 1501 by omega,
      show i ≠ 1502 by omega,show i ≠ 1503 by omega,show i ≠ 1504 by omega,
      show i ≠ 1505 by omega,show i ≠ 1506 by omega,show i ≠ 1507 by omega,
      show i ≠ 1508 by omega,show i ≠ 1509 by omega,show i ≠ 1510 by omega,
      show i ≠ 1511 by omega,show i ≠ 1512 by omega,show i ≠ 1513 by omega,
      show i ≠ 1514 by omega,show i ≠ 1515 by omega,show i ≠ 1516 by omega,
      show i ≠ 1517 by omega,show i ≠ 1518 by omega,show i ≠ 1519 by omega,
      show i ≠ 1520 by omega,show i ≠ 1521 by omega,show i ≠ 1522 by omega,
      show i ≠ 1523 by omega,show i ≠ 1524 by omega,show i ≠ 1525 by omega,
      show i ≠ 1526 by omega,show i ≠ 1527 by omega,show i ≠ 1528 by omega,
      show i ≠ 1529 by omega,show i ≠ 1530 by omega] using ixP i hi
  refine ⟨entered (cleared v),e2,entered_halted _,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [entered,cached] using cache 1610 (by decide)
  · simpa [entered,cached] using cache 1611 (by decide)
  · simpa [entered,cached] using cache 1612 (by decide)
  · simpa [entered,cached] using cache 1613 (by decide)
  · simpa [entered,cached] using cache 1614 (by decide)
  · intro i hi hj
    interval_cases i <;> simp [entered,cleared]
  · simpa [entered,cleared,cached] using cursorP
  · simpa [entered,cleared,cached] using natP
  · simpa [entered,cleared,cached] using realP
  · simpa [entered,cleared,cached] using memP
  · intro i hi h6 h10 h11 h12 h13 h14 h16
    have h := cache i hi
    simpa [entered,cached,show i ≠ 1500 by omega,show i ≠ 1501 by omega,
      show i ≠ 1502 by omega,show i ≠ 1503 by omega,show i ≠ 1504 by omega,
      show i ≠ 1506 by omega,show i ≠ 1515 by omega,
      Function.update_of_ne h6,Function.update_of_ne h10,Function.update_of_ne h11,
      Function.update_of_ne h12,Function.update_of_ne h13,Function.update_of_ne h14,Function.update_of_ne h16] using h
  · intro i hi
    exact regP i hi

theorem enterProgram_in_caller (before after : Program) (stop : Instruction)
    (initial : MachineState) (hpc : initial.pc = before.length) :
    ∃ final, execute (embedProgram before enterProgram after stop) 207 initial = some final ∧
      (embedProgram before enterProgram after stop)[final.pc]? = some stop ∧ final.pc = before.length+207 ∧
      final.indices 1500 = initial.indices 1305 ∧ final.indices 1501 = initial.indices 1284 ∧
      final.indices 1502 = initial.indices 1504 ∧
      final.indices 1503 = initial.indices 1504+initial.indices 1305*2 ∧
      final.indices 1504 = initial.indices 1504+(initial.indices 1305+initial.indices 1284)*2 ∧
      (∀ i, 5 ≤ i → i < 31 → final.indices (1500+i) = 0) ∧
      final.indices 1590 = initial.indices 1590+39 ∧
      (∀ i < 31, final.memory (initial.indices 1605+initial.indices 1590+i) = ((cached initial).indices (1500+i) : ℝ)) ∧
      (∀ i < 8, final.memory (initial.indices 1605+initial.indices 1590+31+i) = initial.registers (32+i)) ∧
      (∀ x, x < initial.indices 1605+initial.indices 1590 ∨
        initial.indices 1605+initial.indices 1590+39 ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1600 ≤ i → i ≠ 1606 → i ≠ 1610 → i ≠ 1611 → i ≠ 1612 → i ≠ 1613 → i ≠ 1614 → i ≠ 1616 →
        final.indices i = initial.indices i) ∧
      (∀ i, 8 ≤ i → final.registers i = initial.registers i) := by
  obtain ⟨final,hRun,hHalt,hPc,hN,hM,hF,hG,hW,hZero,hCursor,hNWords,hRWords,hMem,hIx,hReal⟩ :=
    enterProgram_correct {initial with pc := 0} rfl
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before enterProgram after stop 207 {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨relocateState before.length final,hAll,
    embedProgram_halt_target before enterProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hN,hM,hF,hG,hW,hZero,hCursor,hNWords,hRWords,hMem,hIx,hReal⟩

end NLAPolynomialFirstChildControl
end
