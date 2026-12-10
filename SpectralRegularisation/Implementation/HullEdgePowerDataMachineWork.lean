module

public import SpectralRegularisation.Implementation.HullStackPairLoaderMachineWork

@[expose] public section

noncomputable section

set_option maxRecDepth 8192

namespace NLAHullEdgePowerDataMachine

open DeterministicSpectralRegularisation NLAHullWordStack
open NLAHullStackPairLoaderMachine (loaderProgram loaderProgram_length loaderProgram_in_caller)

def edgeAfter : Program := [
  .indexSub 188 161 160 54,.indexMul 145 188 189 55,
  .indexMul 145 145 190 56,.div 10 225 226 57,.halt]

/-- From the top two ordinary paired hull words, compute the actual width,
    p=2*width*N natural exponent and norm-square ratio A. N is input190. -/
def edgeProgram : Program := embedProgram [] loaderProgram edgeAfter (.indexLiteral 189 2 53)

theorem edgeProgram_length : edgeProgram.length = 58 := by decide

def preparedState (s : MachineState) : MachineState :=
  let width := s.indices 161-s.indices 160
  let ix := Function.update s.indices 189 2
  let ix := Function.update ix 188 width
  let ix := Function.update ix 145 (width*2*s.indices 190)
  {s with pc := 57,indices := ix,registers := Function.update s.registers 10 (s.registers 225/s.registers 226)}

theorem preparedState_execute (s : MachineState) (hpc : s.pc = 52)
    (hFetch : edgeProgram[s.pc]? = some (.indexLiteral 189 2 53)) (hDenom : s.registers 226 ≠ 0) :
    execute edgeProgram 5 s = some (preparedState s) := by
  let started : MachineState := {s with pc := 53,indices := Function.update s.indices 189 2}
  have hFirst : execute edgeProgram 1 s = some started := by simp [execute,step,hFetch,started]
  have hRest : execute edgeProgram 4 started = some (preparedState s) := by
    simp [execute,step,edgeProgram,embedProgram,List.getElem?_append,loaderProgram_length,
      edgeAfter,started,preparedState,hDenom]
  rw [show 5 = 1+4 by decide,execute_add,hFirst,Option.bind_some]
  exact hRest

theorem edgeProgram_correct (a b : WordVertex) (rest : List WordVertex) (base N : ℕ)
    (hb : 0 < b.2) (s : MachineState) (hpc : s.pc = 0)
    (hCount : s.indices 170 = (b :: a :: rest).length) (hBase : s.indices 171 = base)
    (hN : s.indices 190 = N) (hRep : StackRep s.memory base (b :: a :: rest)) :
    ∃ steps final, execute edgeProgram steps s = some final ∧ Halted edgeProgram final ∧
      final.pc = 57 ∧ final.indices 160 = a.1 ∧ final.indices 161 = b.1 ∧
      final.indices 188 = b.1-a.1 ∧ final.indices 145 = 2*(b.1-a.1)*N ∧
      final.registers 10 = a.2/b.2 ∧ final.indices 177 = 1 ∧ final.indices 178 = 2 ∧
      final.memory = s.memory ∧
      (∀ i, 5 ≤ i → i ≠ 145 → i ≠ 160 → i ≠ 161 → i ≠ 162 → i ≠ 177 → i ≠ 178 →
        i ≠ 181 → i ≠ 183 → i ≠ 186 → i ≠ 188 → i ≠ 189 → final.indices i = s.indices i) ∧
      (∀ i, 4 ≤ i → i ≠ 10 → i ≠ 225 → i ≠ 226 → final.registers i = s.registers i) ∧
      steps ≤ 11*(Nat.clog 2 (a.1+1)+Nat.clog 2 (b.1+1))+39 := by
  obtain ⟨t,loaded,hLoad,hStop,hLoadedPC,hA,hB,hC,hX,hY,hOne,hTwo,hZero,hMem,hIx,hReg,ht⟩ :=
    loaderProgram_in_caller [] edgeAfter (.indexLiteral 189 2 53) a b rest base (s.indices 172) s hpc
      hCount hBase rfl hRep
  change execute edgeProgram t s = some loaded at hLoad
  change edgeProgram[loaded.pc]? = some (.indexLiteral 189 2 53) at hStop
  have hPc52 : loaded.pc = 52 := by simpa using hLoadedPC
  have hLoadedN : loaded.indices 190 = N :=
    (hIx 190 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hN
  have hFinish := preparedState_execute loaded hPc52 hStop (by rw [hY]; exact ne_of_gt hb)
  have hTrace : execute edgeProgram (t+5) s = some (preparedState loaded) := by
    rw [execute_add,hLoad,Option.bind_some]
    exact hFinish
  refine ⟨t+5,preparedState loaded,hTrace,?_,rfl,?_,?_,?_,?_,?_,?_,?_,hMem,?_,?_,by omega⟩
  · simp [Halted,preparedState,edgeProgram,embedProgram,List.getElem?_append,loaderProgram_length,edgeAfter]
  · simpa [preparedState] using hA
  · simpa [preparedState] using hB
  · simp [preparedState,hA,hB]
  · simp [preparedState,hA,hB,hLoadedN,Nat.mul_comm 2]
  · simp [preparedState,hX,hY]
  · simpa [preparedState] using hOne
  · simpa [preparedState] using hTwo
  · intro i hi hi145 hi160 hi161 hi162 hi177 hi178 hi181 hi183 hi186 hi188 hi189
    simp only [preparedState,Function.update_of_ne hi145,Function.update_of_ne hi188,Function.update_of_ne hi189]
    exact hIx i hi hi160 hi161 hi162 hi177 hi178 hi181 hi183 hi186
  · intro i hi hi10 hi225 hi226
    simp only [preparedState,Function.update_of_ne hi10]
    exact hReg i hi hi225 hi226

theorem edgeProgram_in_caller (before after : Program) (stop : Instruction)
    (a b : WordVertex) (rest : List WordVertex) (base N : ℕ)
    (hb : 0 < b.2) (s : MachineState) (hpc : s.pc = before.length)
    (hCount : s.indices 170 = (b :: a :: rest).length) (hBase : s.indices 171 = base)
    (hN : s.indices 190 = N) (hRep : StackRep s.memory base (b :: a :: rest)) :
    ∃ steps final, execute (embedProgram before edgeProgram after stop) steps s = some final ∧
      (embedProgram before edgeProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+57 ∧ final.indices 160 = a.1 ∧ final.indices 161 = b.1 ∧
      final.indices 188 = b.1-a.1 ∧ final.indices 145 = 2*(b.1-a.1)*N ∧
      final.registers 10 = a.2/b.2 ∧ final.indices 177 = 1 ∧ final.indices 178 = 2 ∧
      final.memory = s.memory ∧
      (∀ i, 5 ≤ i → i ≠ 145 → i ≠ 160 → i ≠ 161 → i ≠ 162 → i ≠ 177 → i ≠ 178 →
        i ≠ 181 → i ≠ 183 → i ≠ 186 → i ≠ 188 → i ≠ 189 → final.indices i = s.indices i) ∧
      (∀ i, 4 ≤ i → i ≠ 10 → i ≠ 225 → i ≠ 226 → final.registers i = s.registers i) ∧
      steps ≤ 11*(Nat.clog 2 (a.1+1)+Nat.clog 2 (b.1+1))+39 := by
  obtain ⟨t,final,hRun,hHalt,hPc,hA,hB,hWidth,hExponent,hRatio,hOne,hTwo,hMem,hIx,hReg,ht⟩ :=
    edgeProgram_correct a b rest base N hb {s with pc := 0} rfl hCount hBase hN hRep
  have hStart : relocateState before.length {s with pc := 0} = s := by
    change {s with pc := before.length+0} = s
    rw [Nat.add_zero,← hpc]
  have hAll := embedProgram_execute before edgeProgram after stop t {s with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨t,relocateState before.length final,hAll,
    embedProgram_halt_target before edgeProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hA,hB,hWidth,hExponent,hRatio,hOne,hTwo,hMem,hIx,hReg,ht⟩

theorem edgeProgram_positive_data (a b : WordVertex) (rest : List WordVertex) (base N m : ℕ)
    (ha : 0 < a.2) (hb : 0 < b.2) (hab : a.1 < b.1) (hNPos : 0 < N)
    (haBound : a.1 ≤ m) (hbBound : b.1 ≤ m)
    (s : MachineState) (hpc : s.pc = 0)
    (hCount : s.indices 170 = (b :: a :: rest).length) (hBase : s.indices 171 = base)
    (hN : s.indices 190 = N) (hRep : StackRep s.memory base (b :: a :: rest)) :
    ∃ steps final, execute edgeProgram steps s = some final ∧ Halted edgeProgram final ∧
      final.indices 188 = b.1-a.1 ∧ final.indices 145 = 2*(b.1-a.1)*N ∧ 0 < final.indices 145 ∧
      final.registers 10 = a.2/b.2 ∧ 0 < final.registers 10 ∧ final.memory = s.memory ∧
      steps ≤ 22*Nat.clog 2 (m+1)+39 := by
  obtain ⟨t,final,hRun,hHalt,hPc,hA,hB,hWidth,hExponent,hRatio,hOne,hTwo,hMem,hIx,hReg,ht⟩ :=
    edgeProgram_correct a b rest base N hb s hpc hCount hBase hN hRep
  have h1 := Nat.clog_mono_right 2 (Nat.add_le_add_right haBound 1)
  have h2 := Nat.clog_mono_right 2 (Nat.add_le_add_right hbBound 1)
  refine ⟨t,final,hRun,hHalt,hWidth,hExponent,?_,hRatio,?_,hMem,by omega⟩
  · rw [hExponent]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hab)) hNPos
  · rw [hRatio]
    exact div_pos ha hb

end NLAHullEdgePowerDataMachine

end
