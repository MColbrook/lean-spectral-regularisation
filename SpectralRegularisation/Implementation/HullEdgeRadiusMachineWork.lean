module

public import SpectralRegularisation.Implementation.HullEdgePowerDataMachineWork
public import SpectralRegularisation.Implementation.HullEdgeImplicitRootWork
public import SpectralRegularisation.Implementation.ScalarRadiusEnclosureMachineWork

@[expose] public section

noncomputable section

set_option maxRecDepth 8192

namespace NLAHullEdgeRadiusMachine

open DeterministicSpectralRegularisation NLAHullWordStack NLAHullEdgePowerDataMachine
open NLAHullEdgeImplicitRoot NLARootRadiusEndpoints NLARootRadiusCost

def estimate (a b : WordVertex) (N : ℕ) : ℝ := positiveRoot (a.2/b.2) (2*(b.1-a.1)*N)

def radiusAfter : Program := NLAScalarRadiusEnclosureMachine.enclosureProgram.map (relocateInstruction 58 .halt)

/-- This program loads the ordinary hull words, computes ratio/exponent and
    executes both branches of the field-only scalar enclosure routine. -/
def radiusProgram : Program := embedProgram [] edgeProgram radiusAfter (.indexLiteral 191 0 58)

def enclosureBefore : Program := edgeProgram.map (relocateInstruction 0 (.indexLiteral 191 0 58))

def indexScratch : List ℕ := [145,160,161,162,177,178,181,183,186,188,189,191]

theorem enclosureBefore_length : enclosureBefore.length = 58 := by
  simp [enclosureBefore,edgeProgram_length]

theorem radiusProgram_length : radiusProgram.length = 246 := by decide

theorem radiusProgram_as_enclosure : radiusProgram =
    embedProgram enclosureBefore NLAScalarRadiusEnclosureMachine.enclosureProgram [] .halt := by rfl

theorem radiusProgram_correct (a b : WordVertex) (rest : List WordVertex) (stackBase N m B workBase : ℕ)
    (ha : 0 < a.2) (hb : 0 < b.2) (hab : a.1 < b.1) (hNPos : 0 < N) (hm : 2 ≤ m)
    (hCap : estimate a b N ≤ 64)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hCount : initial.indices 170 = (b :: a :: rest).length) (hStack : initial.indices 171 = stackBase)
    (hN : initial.indices 190 = N) (hM : initial.indices 141 = m) (hB : initial.indices 140 = B)
    (hWork : initial.indices 125 = workBase) (hRep : StackRep initial.memory stackBase (b :: a :: rest)) :
    ∃ steps final, execute radiusProgram steps initial = some final ∧ Halted radiusProgram final ∧
      final.pc = 245 ∧ final.indices 188 = b.1-a.1 ∧ final.indices 145 = 2*(b.1-a.1)*N ∧
      final.registers 13 = (endpoints m B (estimate a b N)).1 ∧
      final.registers 14 = (endpoints m B (estimate a b N)).2 ∧
      (∀ address, address < workBase ∨ workBase+(Nat.clog 2 (B+9)+1) ≤ address →
        final.memory address = initial.memory address) ∧
      (∀ i, 144 ≤ i → i ∉ indexScratch → final.indices i = initial.indices i) ∧
      (∀ i, 225 ≤ i → i ≠ 225 → i ≠ 226 → final.registers i = initial.registers i) ∧
      steps ≤ 11*(Nat.clog 2 (a.1+1)+Nat.clog 2 (b.1+1))+40+scalarCost (2*(b.1-a.1)*N) m B := by
  have hp : 0 < 2*(b.1-a.1)*N :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hab)) hNPos
  have hq : 0 < estimate a b N := positiveRoot_pos _ _
  have hPower : estimate a b N ^ (2*(b.1-a.1)*N) = a.2/b.2 :=
    positiveRoot_pow _ _ (div_pos ha hb) hp
  obtain ⟨t1,loaded,hLoad,hStop,hLoadedPC,hA,hBIndex,hWidth,hExponent,hRatio,hOne,hTwo,hMemory,hIx,hReg,ht1⟩ :=
    edgeProgram_in_caller [] radiusAfter (.indexLiteral 191 0 58) a b rest stackBase N hb
      initial hpc hCount hStack hN hRep
  change execute radiusProgram t1 initial = some loaded at hLoad
  change radiusProgram[loaded.pc]? = some (.indexLiteral 191 0 58) at hStop
  have hPc57 : loaded.pc = 57 := by simpa using hLoadedPC
  let ready : MachineState := {loaded with pc := 58,indices := Function.update loaded.indices 191 0}
  have hBridge : execute radiusProgram 1 loaded = some ready := by simp [execute,step,hStop,ready]
  have hKeepLow (i : ℕ) (hi : 5 ≤ i) (hiTop : i ≤ 144) : loaded.indices i = initial.indices i :=
    hIx i hi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨t2,final,hEnclose,hHalt,hFinalPC,hL,hU,hMem2,hIx2,hReg2,ht2⟩ :=
    NLAScalarRadiusEnclosureMachine.enclosureProgram_in_caller enclosureBefore [] .halt
      (2*(b.1-a.1)*N) m B workBase hp hm (estimate a b N) hq.le hCap ready
      (by simp [ready,enclosureBefore_length])
      (by simpa [ready] using (hKeepLow 140 (by decide) (by decide)).trans hB)
      (by simpa [ready] using (hKeepLow 141 (by decide) (by decide)).trans hM)
      (by simpa [ready] using hExponent)
      (by simpa [ready] using (hKeepLow 125 (by decide) (by decide)).trans hWork)
      (by change loaded.registers 10 = _; exact hRatio.trans hPower.symm)
  rw [← radiusProgram_as_enclosure] at hEnclose hHalt
  have hTrace : execute radiusProgram (t1+1+t2) initial = some final := by
    rw [execute_add,execute_add,hLoad,Option.bind_some,hBridge,Option.bind_some]
    exact hEnclose
  refine ⟨t1+1+t2,final,hTrace,hHalt,?_,?_,?_,hL,hU,?_,?_,?_,by omega⟩
  · simpa [enclosureBefore_length] using hFinalPC
  · simpa [ready] using (hIx2 188 (by decide)).trans hWidth
  · simpa [ready] using (hIx2 145 (by decide)).trans hExponent
  · intro address hAddress
    exact (hMem2 address hAddress).trans (congrFun hMemory address)
  · intro i hi hn
    simp only [indexScratch,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
    rw [hIx2 i hi]
    simp only [ready,Function.update_of_ne (by omega : i ≠ 191)]
    exact hIx i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro i hi hi225 hi226
    rw [hReg2 i hi]
    exact hReg i (by omega) (by omega) hi225 hi226

theorem radiusProgram_in_caller (before after : Program) (stop : Instruction)
    (a b : WordVertex) (rest : List WordVertex) (stackBase N m B workBase : ℕ)
    (ha : 0 < a.2) (hb : 0 < b.2) (hab : a.1 < b.1) (hNPos : 0 < N) (hm : 2 ≤ m)
    (hCap : estimate a b N ≤ 64)
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hCount : initial.indices 170 = (b :: a :: rest).length) (hStack : initial.indices 171 = stackBase)
    (hN : initial.indices 190 = N) (hM : initial.indices 141 = m) (hB : initial.indices 140 = B)
    (hWork : initial.indices 125 = workBase) (hRep : StackRep initial.memory stackBase (b :: a :: rest)) :
    ∃ steps final, execute (embedProgram before radiusProgram after stop) steps initial = some final ∧
      (embedProgram before radiusProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+245 ∧ final.indices 188 = b.1-a.1 ∧ final.indices 145 = 2*(b.1-a.1)*N ∧
      final.registers 13 = (endpoints m B (estimate a b N)).1 ∧
      final.registers 14 = (endpoints m B (estimate a b N)).2 ∧
      (∀ address, address < workBase ∨ workBase+(Nat.clog 2 (B+9)+1) ≤ address →
        final.memory address = initial.memory address) ∧
      (∀ i, 144 ≤ i → i ∉ indexScratch → final.indices i = initial.indices i) ∧
      (∀ i, 225 ≤ i → i ≠ 225 → i ≠ 226 → final.registers i = initial.registers i) ∧
      steps ≤ 11*(Nat.clog 2 (a.1+1)+Nat.clog 2 (b.1+1))+40+scalarCost (2*(b.1-a.1)*N) m B := by
  obtain ⟨t,final,hRun,hHalt,hPc,hWidth,hExponent,hL,hU,hMemory,hIx,hReg,ht⟩ :=
    radiusProgram_correct a b rest stackBase N m B workBase ha hb hab hNPos hm hCap
      {initial with pc := 0} rfl hCount hStack hN hM hB hWork hRep
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,← hpc]
  have hAll := embedProgram_execute before radiusProgram after stop t {initial with pc := 0} final hRun
  rw [hStart] at hAll
  refine ⟨t,relocateState before.length final,hAll,
    embedProgram_halt_target before radiusProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hWidth,hExponent,hL,hU,hMemory,?_,?_,ht⟩
  · intro i hi hn
    exact hIx i hi hn
  · intro i hi hi225 hi226
    exact hReg i hi hi225 hi226

theorem radiusProgram_enclosure (a b : WordVertex) (rest : List WordVertex) (stackBase N m B workBase : ℕ)
    (ha : 0 < a.2) (hb : 0 < b.2) (hab : a.1 < b.1) (hNPos : 0 < N) (hm : 2 ≤ m)
    (r : ℝ) (hr : 0 ≤ r) (hrCap : r ≤ 17)
    (hLower : estimate a b N/(1+NLARootRadiusNumerics.relativeRadiusError m) ≤ r)
    (hUpper : r ≤ estimate a b N*(1+NLARootRadiusNumerics.relativeRadiusError m))
    (initial : MachineState) (hpc : initial.pc = 0)
    (hCount : initial.indices 170 = (b :: a :: rest).length) (hStack : initial.indices 171 = stackBase)
    (hN : initial.indices 190 = N) (hM : initial.indices 141 = m) (hB : initial.indices 140 = B)
    (hWork : initial.indices 125 = workBase) (hRep : StackRep initial.memory stackBase (b :: a :: rest)) :
    ∃ steps final, execute radiusProgram steps initial = some final ∧ Halted radiusProgram final ∧
      final.registers 13 ≤ r ∧ r ≤ final.registers 14 ∧
      ((final.registers 13 = 0 ∧ final.registers 14 = (1+NLARootRadiusNumerics.relativeRadiusError m)*threshold B) ∨
        (0 < final.registers 13 ∧ final.registers 14/final.registers 13 ≤ 1+4*NLARootRadiusNumerics.relativeRadiusError m)) ∧
      (r < threshold B/(1+NLARootRadiusNumerics.relativeRadiusError m) → final.registers 13 = 0) ∧
      (∀ address, address < workBase ∨ workBase+(Nat.clog 2 (B+9)+1) ≤ address →
        final.memory address = initial.memory address) ∧
      steps ≤ 11*(Nat.clog 2 (a.1+1)+Nat.clog 2 (b.1+1))+40+scalarCost (2*(b.1-a.1)*N) m B := by
  have hCap : estimate a b N ≤ 64 := (NLARootRadiusGrid.implicit_estimate_upper_bound m hm _ r hrCap hLower).le
  obtain ⟨t,final,hRun,hHalt,hPc,hWidth,hExponent,hL,hU,hMemory,hIx,hReg,ht⟩ :=
    radiusProgram_correct a b rest stackBase N m B workBase ha hb hab hNPos hm hCap
      initial hpc hCount hStack hN hM hB hWork hRep
  have hBounds := endpoints_enclose m B hm (estimate a b N) r hr hCap hLower hUpper
  have hAlternative :
      ((endpoints m B (estimate a b N)).1 = 0 ∧
        (endpoints m B (estimate a b N)).2 = (1+NLARootRadiusNumerics.relativeRadiusError m)*threshold B) ∨
      (0 < (endpoints m B (estimate a b N)).1 ∧
        (endpoints m B (estimate a b N)).2/(endpoints m B (estimate a b N)).1 ≤
          1+4*NLARootRadiusNumerics.relativeRadiusError m) := by
    by_cases h : estimate a b N ≤ threshold B
    · left; simp [endpoints,h]
    · exact Or.inr (positive_endpoints_width m B hm _ (lt_of_not_ge h) hCap)
  refine ⟨t,final,hRun,hHalt,by simpa only [hL] using hBounds.1,
    by simpa only [hU] using hBounds.2,by simpa only [hL,hU] using hAlternative,?_,hMemory,ht⟩
  intro hSmall
  have hZero := congrArg Prod.fst (zero_of_small_true_radius m B hm (estimate a b N) r hLower hSmall)
  exact hL.trans hZero

end NLAHullEdgeRadiusMachine

end
