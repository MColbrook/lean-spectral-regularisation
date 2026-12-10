module

public import SpectralRegularisation.Implementation.HullInsertControlMachineWork

@[expose] public section

noncomputable section

set_option maxRecDepth 8192

namespace NLAHullInsertLoopMachine

open DeterministicSpectralRegularisation NLAHullWordStack NLAUpperHullGeometry
open NLAHullInsertControlMachine
open scoped Classical

def indexScratch : List ℕ := [160,161,162,163,164,165,170,177,178,181,182,183,186]
def registerScratch : List ℕ := [225,226,228,230]

def IndexFrame (s t : MachineState) : Prop :=
  ∀ i, 5 ≤ i → i ∉ indexScratch → t.indices i = s.indices i

def RegisterFrame (s t : MachineState) : Prop :=
  ∀ i, 6 ≤ i → i ∉ registerScratch → t.registers i = s.registers i

theorem indexFrame_trans {s t u : MachineState} (hst : IndexFrame s t) (htu : IndexFrame t u) :
    IndexFrame s u := by intro i hi hn; exact (htu i hi hn).trans (hst i hi hn)

theorem registerFrame_trans {s t u : MachineState} (hst : RegisterFrame s t) (htu : RegisterFrame t u) :
    RegisterFrame s u := by intro i hi hn; exact (htu i hi hn).trans (hst i hi hn)

structure StateResult (base : ℕ) (old target : List WordVertex) (s t : MachineState) : Prop where
  halted : Halted insertProgram t
  pc : t.pc = 144
  count : t.indices 170 = target.length
  representation : StackRep t.memory base target
  two : t.indices 178 = 2
  memory : ∀ a, a < base ∨ base+2*old.length+2 ≤ a → t.memory a = s.memory a
  indices : IndexFrame s t
  registers : RegisterFrame s t

def unitCost (m : ℕ) : ℕ := 61*Nat.clog 2 (m+1)+90

theorem push_terminal (stack : List WordVertex) (v : WordVertex) (base : ℕ)
    (s : MachineState) (hpc : s.pc = 135) (hCount : s.indices 170 = stack.length)
    (hBase : s.indices 171 = base) (hIndex : s.indices 172 = v.1) (hWord : s.registers 227 = v.2)
    (hRep : StackRep s.memory base stack) :
    ∃ final, execute insertProgram 9 s = some final ∧ StateResult base stack (v :: stack) s final := by
  obtain ⟨final,hRun,hStop,hPc,hCountF,hOne,hTwo,hRepF,hMem,hIx,hReg⟩ :=
    NLAHullStackPushMachine.pushProgram_in_caller pushBefore [] .halt stack v base s
      (by simpa [pushBefore_length] using hpc) hCount hBase hIndex hWord hRep
  rw [← insertProgram_as_push] at hRun hStop
  refine ⟨final,hRun,⟨hStop,?_,hCountF,hRepF,hTwo,?_,?_,?_⟩⟩
  · simpa [pushBefore_length] using hPc
  · intro a ha
    exact hMem a (by rcases ha with ha|ha; exact Or.inl (by omega); exact Or.inr ha)
  · intro i hi hn
    simp only [indexScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
    exact hIx i (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro i hi hn
    exact hReg i (by omega)

theorem short_insert (stack : List WordVertex) (v : WordVertex) (h : stack.length < 2) :
    insertWord stack v = v :: stack := by
  cases stack with
  | nil => simp [insertWord]
  | cons b tail =>
    cases tail with
    | nil => simp [insertWord]
    | cons a rest => simp only [List.length_cons] at h; omega

theorem short_loop (stack : List WordVertex) (v : WordVertex) (base m : ℕ)
    (hShort : stack.length < 2)
    (s : MachineState) (hpc : s.pc = 2) (hCount : s.indices 170 = stack.length)
    (hBase : s.indices 171 = base) (hIndex : s.indices 172 = v.1) (hWord : s.registers 227 = v.2)
    (hRep : StackRep s.memory base stack) (hTwo : s.indices 178 = 2) :
    ∃ steps final, execute insertProgram steps s = some final ∧
      StateResult base stack (insertWord stack v) s final ∧
      steps ≤ (stack.length+2-(insertWord stack v).length)*unitCost m := by
  let started : MachineState := {s with pc := 135}
  have hGuard : execute insertProgram 1 s = some started := by
    simpa only [hCount,hTwo,if_pos hShort] using guard_execute s hpc
  obtain ⟨final,hRun,hFinal⟩ := push_terminal stack v base started rfl hCount hBase hIndex hWord hRep
  have hInsert := short_insert stack v hShort
  have hTrace : execute insertProgram 10 s = some final := by
    rw [show 10 = 1+9 by decide,execute_add,hGuard,Option.bind_some]
    exact hRun
  refine ⟨10,final,hTrace,?_,?_⟩
  · rw [hInsert]
    exact ⟨hFinal.halted,hFinal.pc,hFinal.count,hFinal.representation,hFinal.two,
      hFinal.memory,hFinal.indices,hFinal.registers⟩
  · simp only [hInsert,List.length_cons]
    have hDifference : stack.length+2-(stack.length+1) = 1 := by omega
    rw [hDifference,Nat.one_mul]
    unfold unitCost
    omega

/-- Every recursive pop is discharged by induction on the actual stack list.
    The cost coefficient is the number of popped vertices plus one push. -/
theorem loop_correct (stack : List WordVertex) (v : WordVertex) (base m : ℕ)
    (hv : 0 < v.2) (hvBound : v.1 ≤ m) :
    ∀ (s : MachineState), s.pc = 2 →
      (∀ a ∈ stack, 0 < a.2) → stack.Pairwise (fun b a => a.1 < b.1) →
      (∀ a ∈ stack, a.1 < v.1) → (∀ a ∈ stack, a.1 ≤ m) →
      s.indices 170 = stack.length → s.indices 171 = base → s.indices 172 = v.1 →
      s.registers 227 = v.2 → StackRep s.memory base stack → s.indices 178 = 2 → s.registers 231 = 1 →
      ∃ steps final, execute insertProgram steps s = some final ∧
        StateResult base stack (insertWord stack v) s final ∧
        steps ≤ (stack.length+2-(insertWord stack v).length)*unitCost m := by
  induction stack with
  | nil =>
    intro s hpc hPositive hOrder hAbove hBounds hCount hBase hIndex hWord hRep hTwo hUnit
    exact short_loop [] v base m (by simp) s hpc hCount hBase hIndex hWord hRep hTwo
  | cons b tail ih =>
    intro s hpc hPositive hOrder hAbove hBounds hCount hBase hIndex hWord hRep hTwo hUnit
    cases tail with
    | nil =>
      exact short_loop [b] v base m (by simp) s hpc hCount hBase hIndex hWord hRep hTwo
    | cons a rest =>
      have hLong : ¬ (b :: a :: rest).length < 2 := by simp
      let entered : MachineState := {s with pc := 3}
      have hGuard : execute insertProgram 1 s = some entered := by
        simpa only [hCount,hTwo,if_neg hLong] using guard_execute s hpc
      have hAB : a.1 < b.1 := (List.pairwise_cons.mp hOrder).1 a (by simp)
      obtain ⟨t,s2,hRound,hPc2,hFetch,hFlag,hOne2,hTwo2,hMemory2,hIx2,hReg2,ht⟩ :=
        chord_round a b v rest base m (hBounds a (by simp)) (hBounds b (by simp)) hvBound
          hAB (hAbove b (by simp)) (hPositive a (by simp)) (hPositive b (by simp)) hv entered rfl
          hCount hBase hIndex hWord hRep
      have hRoundIx : IndexFrame s s2 := by
        intro i hi hn
        simp only [indexScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
        exact hIx2 i hi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)
      have hRoundReg : RegisterFrame s s2 := by
        intro i hi hn
        simp only [registerScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
        exact hReg2 i hi (by omega) (by omega) (by omega) (by omega)
      have hCount2 : s2.indices 170 = (b :: a :: rest).length :=
        (hIx2 170 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega)).trans hCount
      have hBase2 : s2.indices 171 = base := (hRoundIx 171 (by decide) (by decide)).trans hBase
      have hIndex2 : s2.indices 172 = v.1 := (hRoundIx 172 (by decide) (by decide)).trans hIndex
      have hWord2 : s2.registers 227 = v.2 := (hRoundReg 227 (by decide) (by decide)).trans hWord
      have hUnit2 : s2.registers 231 = 1 := (hRoundReg 231 (by decide) (by decide)).trans hUnit
      have hRep2 : StackRep s2.memory base (b :: a :: rest) := by rw [hMemory2]; exact hRep
      by_cases hBad : removable (toLogVertex a) (toLogVertex b) (toLogVertex v)
      · let popping : MachineState := {s2 with pc := 134}
        have hBranch : execute insertProgram 1 s2 = some popping := by
          simpa [hFlag,hBad,hUnit2,popping] using decision_execute s2 hPc2 hFetch
        let popped : MachineState := {popping with
          pc := 2
          indices := Function.update popping.indices 170 (popping.indices 170-popping.indices 177)}
        have hPop : execute insertProgram 1 popping = some popped := pop_execute popping rfl
        have hPoppedMemory : popped.memory = s.memory := hMemory2
        have hPoppedCount : popped.indices 170 = (a :: rest).length := by
          simp only [popped,popping,Function.update_self,hCount2,hOne2,List.length_cons]
          omega
        have hPoppedIx : IndexFrame s popped := by
          intro i hi hn
          have hi170 : i ≠ 170 := by
            simp only [indexScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
            omega
          simpa only [popped,popping,Function.update_of_ne hi170] using hRoundIx i hi hn
        have hPoppedReg : RegisterFrame s popped := hRoundReg
        have hPoppedBase : popped.indices 171 = base := (hPoppedIx 171 (by decide) (by decide)).trans hBase
        have hPoppedIndex : popped.indices 172 = v.1 := (hPoppedIx 172 (by decide) (by decide)).trans hIndex
        have hPoppedWord : popped.registers 227 = v.2 := (hPoppedReg 227 (by decide) (by decide)).trans hWord
        have hPoppedRep : StackRep popped.memory base (a :: rest) := by rw [hPoppedMemory]; exact hRep.1
        have hPoppedTwo : popped.indices 178 = 2 := by simpa [popped,popping] using hTwo2
        have hPoppedUnit : popped.registers 231 = 1 := hUnit2
        obtain ⟨u,final,hTail,hFinal,hu⟩ := ih popped rfl
          (by intro c hc; exact hPositive c (List.mem_cons_of_mem b hc))
          (List.pairwise_cons.mp hOrder).2
          (by intro c hc; exact hAbove c (List.mem_cons_of_mem b hc))
          (by intro c hc; exact hBounds c (List.mem_cons_of_mem b hc))
          hPoppedCount hPoppedBase hPoppedIndex hPoppedWord hPoppedRep hPoppedTwo hPoppedUnit
        have hInsert : insertWord (b :: a :: rest) v = insertWord (a :: rest) v := by
          rw [insertWord,if_pos hBad]
        have hTrace : execute insertProgram (1+t+1+1+u) s = some final := by
          rw [execute_add,execute_add,execute_add,execute_add,hGuard,Option.bind_some,hRound,Option.bind_some,
            hBranch,Option.bind_some,hPop,Option.bind_some]
          exact hTail
        refine ⟨1+t+1+1+u,final,hTrace,?_,?_⟩
        · rw [hInsert]
          refine ⟨hFinal.halted,hFinal.pc,hFinal.count,hFinal.representation,hFinal.two,?_,
            indexFrame_trans hPoppedIx hFinal.indices,registerFrame_trans hPoppedReg hFinal.registers⟩
          intro address hAddress
          have hFrame := hFinal.memory address (by
            rcases hAddress with hAddress|hAddress
            · exact Or.inl hAddress
            · exact Or.inr (by simp only [List.length_cons] at *; omega))
          exact hFrame.trans (congrFun hPoppedMemory address)
        · have hLen := insertWord_length_le (a :: rest) v
          have hDifference : (b :: a :: rest).length+2-(insertWord (b :: a :: rest) v).length =
              ((a :: rest).length+2-(insertWord (a :: rest) v).length)+1 := by
            rw [hInsert]
            simp only [List.length_cons] at *
            omega
          have hLocal : 1+t+1+1 ≤ unitCost m := by unfold unitCost; omega
          rw [hDifference,Nat.add_mul,Nat.one_mul]
          omega
      · let pushing : MachineState := {s2 with pc := 135}
        have hBranch : execute insertProgram 1 s2 = some pushing := by
          simpa [hFlag,hBad,hUnit2,pushing] using decision_execute s2 hPc2 hFetch
        obtain ⟨final,hPush,hFinal⟩ := push_terminal (b :: a :: rest) v base pushing rfl
          hCount2 hBase2 hIndex2 hWord2 hRep2
        have hInsert : insertWord (b :: a :: rest) v = v :: b :: a :: rest := by
          rw [insertWord,if_neg hBad]
        have hTrace : execute insertProgram (1+t+1+9) s = some final := by
          rw [execute_add,execute_add,execute_add,hGuard,Option.bind_some,hRound,Option.bind_some,
            hBranch,Option.bind_some]
          exact hPush
        refine ⟨1+t+1+9,final,hTrace,?_,?_⟩
        · rw [hInsert]
          refine ⟨hFinal.halted,hFinal.pc,hFinal.count,hFinal.representation,hFinal.two,?_,
            indexFrame_trans hRoundIx hFinal.indices,registerFrame_trans hRoundReg hFinal.registers⟩
          intro address hAddress
          exact (hFinal.memory address hAddress).trans (congrFun hMemory2 address)
        · rw [hInsert]
          have hDifference : (b :: a :: rest).length+2-(v :: b :: a :: rest).length = 1 := by
            simp only [List.length_cons]
            omega
          rw [hDifference,Nat.one_mul]
          unfold unitCost
          omega

theorem insertProgram_correct (stack : List WordVertex) (v : WordVertex) (base m : ℕ)
    (hv : 0 < v.2) (hvBound : v.1 ≤ m)
    (hPositive : ∀ a ∈ stack, 0 < a.2) (hOrder : stack.Pairwise (fun b a => a.1 < b.1))
    (hAbove : ∀ a ∈ stack, a.1 < v.1) (hBounds : ∀ a ∈ stack, a.1 ≤ m)
    (s : MachineState) (hpc : s.pc = 0) (hCount : s.indices 170 = stack.length)
    (hBase : s.indices 171 = base) (hIndex : s.indices 172 = v.1) (hWord : s.registers 227 = v.2)
    (hRep : StackRep s.memory base stack) :
    ∃ steps final, execute insertProgram steps s = some final ∧ Halted insertProgram final ∧
      final.pc = 144 ∧ final.indices 170 = (insertWord stack v).length ∧
      StackRep final.memory base (insertWord stack v) ∧ final.indices 178 = 2 ∧
      (∀ a, a < base ∨ base+2*stack.length+2 ≤ a → final.memory a = s.memory a) ∧
      IndexFrame s final ∧
      (∀ i, 6 ≤ i → i ∉ registerScratch → i ≠ 231 → final.registers i = s.registers i) ∧
      steps ≤ 2+(stack.length+2-(insertWord stack v).length)*unitCost m := by
  let started : MachineState := {s with
    pc := 2
    indices := Function.update s.indices 178 2
    registers := Function.update s.registers 231 1}
  have hStart : execute insertProgram 2 s = some started := setup_execute s hpc
  obtain ⟨t,final,hLoop,hFinal,ht⟩ := loop_correct stack v base m hv hvBound started rfl
    hPositive hOrder hAbove hBounds (by simpa [started] using hCount)
    (by simpa [started] using hBase) (by simpa [started] using hIndex)
    (by simpa [started] using hWord) hRep (by simp [started]) (by simp [started])
  have hTrace : execute insertProgram (2+t) s = some final := by
    rw [execute_add,hStart,Option.bind_some]
    exact hLoop
  refine ⟨2+t,final,hTrace,hFinal.halted,hFinal.pc,hFinal.count,hFinal.representation,hFinal.two,
    hFinal.memory,?_,?_,by omega⟩
  · intro i hi hn
    have hi178 : i ≠ 178 := by
      simp only [indexScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
      omega
    simpa only [started,Function.update_of_ne hi178] using hFinal.indices i hi hn
  · intro i hi hn hi231
    simpa only [started,Function.update_of_ne hi231] using hFinal.registers i hi hn

theorem insertProgram_in_caller (before after : Program) (stop : Instruction)
    (stack : List WordVertex) (v : WordVertex) (base m : ℕ)
    (hv : 0 < v.2) (hvBound : v.1 ≤ m)
    (hPositive : ∀ a ∈ stack, 0 < a.2) (hOrder : stack.Pairwise (fun b a => a.1 < b.1))
    (hAbove : ∀ a ∈ stack, a.1 < v.1) (hBounds : ∀ a ∈ stack, a.1 ≤ m)
    (s : MachineState) (hpc : s.pc = before.length) (hCount : s.indices 170 = stack.length)
    (hBase : s.indices 171 = base) (hIndex : s.indices 172 = v.1) (hWord : s.registers 227 = v.2)
    (hRep : StackRep s.memory base stack) :
    ∃ steps final, execute (embedProgram before insertProgram after stop) steps s = some final ∧
      (embedProgram before insertProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+144 ∧ final.indices 170 = (insertWord stack v).length ∧
      StackRep final.memory base (insertWord stack v) ∧ final.indices 178 = 2 ∧
      (∀ a, a < base ∨ base+2*stack.length+2 ≤ a → final.memory a = s.memory a) ∧
      IndexFrame s final ∧
      (∀ i, 6 ≤ i → i ∉ registerScratch → i ≠ 231 → final.registers i = s.registers i) ∧
      steps ≤ 2+(stack.length+2-(insertWord stack v).length)*unitCost m := by
  obtain ⟨t,final,hRun,hHalt,hPc,hCountF,hRepF,hTwo,hMem,hIx,hReg,ht⟩ :=
    insertProgram_correct stack v base m hv hvBound hPositive hOrder hAbove hBounds
      {s with pc := 0} rfl hCount hBase hIndex hWord hRep
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,← hpc]
  have hAll := embedProgram_execute before insertProgram after stop t {s with pc := 0} final hRun
  rw [hStart] at hAll
  refine ⟨t,relocateState before.length final,hAll,
    embedProgram_halt_target before insertProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hCountF,hRepF,hTwo,hMem,?_,hReg,ht⟩
  intro i hi hn
  exact hIx i hi hn

end NLAHullInsertLoopMachine

end
