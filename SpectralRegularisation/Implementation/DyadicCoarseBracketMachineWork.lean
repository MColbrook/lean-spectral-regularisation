module

public import SpectralRegularisation.Implementation.NaturalCeilLogWork
public import SpectralRegularisation.Implementation.DyadicFactorTableMachineWork
public import SpectralRegularisation.Implementation.DyadicGreedyBracketMachineWork

@[expose] public section

noncomputable section

set_option maxRecDepth 8192

namespace NLADyadicCoarseBracketMachine

open DeterministicSpectralRegularisation NLADyadicRootBracket

def coarsePrefix : Program := [.indexLiteral 142 6 1,.indexAdd 105 140 142 2]

def coarseBridge : Program := [.indexAdd 120 100 142 11]

def factorPrefix : Program := coarsePrefix ++
  NLANaturalCeilLog.ceilLogProgram.map (relocateInstruction 2 (.indexLiteral 142 1 10)) ++ coarseBridge

def greedyPrefix : Program := factorPrefix ++
  NLADyadicFactorTableMachine.factorTableProgram.map (relocateInstruction 11 (.indexLiteral 142 0 20))

/-- Precision140 and memory base125 are ordinary inputs. No depth or factor
    table is supplied. For paper precision B, precision140 must equal B+3. -/
def coarseProgram : Program := embedProgram coarsePrefix NLANaturalCeilLog.ceilLogProgram
  (coarseBridge ++ NLADyadicFactorTableMachine.factorTableProgram.map
    (relocateInstruction 11 (.indexLiteral 142 0 20)) ++
    NLADyadicGreedyBracketMachine.greedyProgram.map (relocateInstruction 20 .halt))
  (.indexLiteral 142 1 10)

theorem factorPrefix_length : factorPrefix.length = 11 := by decide

theorem greedyPrefix_length : greedyPrefix.length = 20 := by decide

theorem coarseProgram_length : coarseProgram.length = 61 := by decide

theorem coarseProgram_as_factor : coarseProgram =
    embedProgram factorPrefix NLADyadicFactorTableMachine.factorTableProgram
      (NLADyadicGreedyBracketMachine.greedyProgram.map (relocateInstruction 20 .halt))
      (.indexLiteral 142 0 20) := by rfl

theorem coarseProgram_as_greedy : coarseProgram =
    embedProgram greedyPrefix NLADyadicGreedyBracketMachine.greedyProgram [] .halt := by rfl

def readyState (s : MachineState) : MachineState :=
  {s with
    pc := 2
    indices := Function.update (Function.update s.indices 142 6) 105 (s.indices 140+6)}

theorem readyState_execute (s : MachineState) (hpc : s.pc = 0) :
    execute coarseProgram 2 s = some (readyState s) := by
  simp [execute,step,coarseProgram,coarsePrefix,embedProgram,hpc,readyState]

def factorReady (s : MachineState) : MachineState :=
  {s with
    pc := 11
    indices := Function.update (Function.update s.indices 142 1) 120 (s.indices 100+1)}

theorem factorReady_execute (s : MachineState) (hpc : s.pc = 9) :
    execute coarseProgram 2 s = some (factorReady s) := by
  simp [execute,step,coarseProgram,coarsePrefix,coarseBridge,embedProgram,
    NLANaturalCeilLog.ceilLogProgram,relocateInstruction,hpc,factorReady]

def greedyReady (s : MachineState) : MachineState :=
  {s with pc := 20,indices := Function.update s.indices 142 0}

theorem greedyReady_execute (s : MachineState) (hpc : s.pc = 19) :
    execute coarseProgram 1 s = some (greedyReady s) := by
  rw [coarseProgram_as_factor]
  simp [execute,step,factorPrefix,coarsePrefix,coarseBridge,embedProgram,
    NLANaturalCeilLog.ceilLogProgram,NLADyadicFactorTableMachine.factorTableProgram,
    relocateInstruction,hpc,greedyReady]

/-- A complete execution from an ordinary precision and arbitrary initial
    memory. The constructed table occupies only ceil(log2(B+6))+1 cells. -/
theorem coarseProgram_correct (p : ℕ) (hp : 0 < p) (r : ℝ) (hRoot : 0 ≤ r)
    (B base : ℕ) (initial : MachineState) (hpc : initial.pc = 0)
    (hB : initial.indices 140 = B) (hBase : initial.indices 125 = base)
    (hP : initial.registers 11 = (p : ℝ)) (hA : initial.registers 10 = r^p) :
    ∃ steps final, execute coarseProgram steps initial = some final ∧ Halted coarseProgram final ∧
      final.pc = 60 ∧ final.registers 201 = coarseBinUpper r B ∧
      (∀ a, a < base ∨ base+(Nat.clog 2 (B+6)+1) ≤ a → final.memory a = initial.memory a) ∧
      (∀ i, 106 ≤ i → i ≠ 120 → i ≠ 121 → i ≠ 122 → i ≠ 124 →
        i ≠ 130 → i ≠ 131 → i ≠ 132 → i ≠ 133 → i ≠ 142 → final.indices i = initial.indices i) ∧
      (∀ i, 7 ≤ i → i ≠ 12 → i ≠ 17 → i ≠ 200 → i ≠ 201 → i ≠ 202 →
        final.registers i = initial.registers i) ∧
      steps ≤ (Nat.clog 2 (B+6)+1)*(13*Nat.clog 2 (p+1)+27)+3*Nat.clog 2 (B+6)+20 := by
  let K := Nat.clog 2 (B+6)
  have hSetup := readyState_execute initial hpc
  obtain ⟨c,hCRun,hCStop,hCPc,hCK,hCP,hCBound,hCPos,hCUpper,hCLeast,hCQ,hCMem,hCReg,hCIx⟩ :=
    NLANaturalCeilLog.ceilLogProgram_in_caller coarsePrefix
      (coarseBridge ++ NLADyadicFactorTableMachine.factorTableProgram.map
        (relocateInstruction 11 (.indexLiteral 142 0 20)) ++
        NLADyadicGreedyBracketMachine.greedyProgram.map (relocateInstruction 20 .halt))
      (.indexLiteral 142 1 10) (B+6) (readyState initial) rfl (by simp [readyState,hB])
  change execute coarseProgram (3*K+5) (readyState initial) = some c at hCRun
  have hCPc9 : c.pc = 9 := by simpa [coarsePrefix] using hCPc
  have hBridge := factorReady_execute c hCPc9
  have hCK' : c.indices 100 = K := hCK
  have hBaseC : c.indices 125 = base := by
    simpa [readyState] using (hCIx 125 (by omega) (by omega) (by omega) (by omega)).trans hBase
  have hPFactor : (factorReady c).registers 11 = (p : ℝ) := (congrFun hCReg 11).trans hP
  have hAFactor : (factorReady c).registers 10 = r^p := (congrFun hCReg 10).trans hA
  obtain ⟨t,hTRun,hTStop,hTPc,hTCount,hTFactor,hTable,hTMem,hTIx,hTReg⟩ :=
    NLADyadicFactorTableMachine.factorTableProgram_in_caller factorPrefix
      (NLADyadicGreedyBracketMachine.greedyProgram.map (relocateInstruction 20 .halt))
      (.indexLiteral 142 0 20) (K+1) base (factorReady c)
      (by simp [factorReady,factorPrefix_length]) (by simp [factorReady,hCK'])
      (by simpa [factorReady] using hBaseC)
  rw [← coarseProgram_as_factor] at hTRun
  have hTPc19 : t.pc = 19 := by simpa [factorPrefix_length] using hTPc
  have hJump := greedyReady_execute t hTPc19
  have hTBase : t.indices 125 = base := by
    simpa [factorReady] using (hTIx 125 (by omega) (by omega) (by omega)).trans hBaseC
  have hTN : t.indices 120 = K+1 := by
    simpa [factorReady,hCK'] using hTIx 120 (by omega) (by omega) (by omega)
  obtain ⟨tg,final,hGRun,hGStop,hGPc,hGCount,hGUpper,hGMem,hGIx,hGReg,hGInputs,hCostG⟩ :=
    NLADyadicGreedyBracketMachine.greedyProgram_in_caller greedyPrefix [] .halt p hp r hRoot
      (K+1) base (greedyReady t) (by simp [greedyReady,greedyPrefix_length])
      (by simpa [greedyReady] using hTN) (by simpa [greedyReady] using hTBase)
      hTable ((hTReg 11 (by omega)).trans hPFactor) ((hTReg 10 (by omega)).trans hAFactor)
  rw [← coarseProgram_as_greedy] at hGRun hGStop
  have hTrace : execute coarseProgram (2+(3*K+5)+2+(5*(K+1)+4)+1+tg) initial = some final := by
    rw [execute_add,execute_add,execute_add,execute_add,execute_add,hSetup,Option.bind_some,
      hCRun,Option.bind_some,hBridge,Option.bind_some,hTRun,Option.bind_some,hJump,Option.bind_some]
    exact hGRun
  refine ⟨2+(3*K+5)+2+(5*(K+1)+4)+1+tg,final,hTrace,hGStop,?_,?_,?_,?_,?_,?_⟩
  · simpa [greedyPrefix_length] using hGPc
  · simpa [NLADyadicGreedyBracketMachine.scanFactors_eq_descendUpper,coarseBinUpper,K] using hGUpper
  · intro a ha
    rw [congrFun hGMem a]
    exact (hTMem a ha).trans (congrFun hCMem a)
  · intro i hi hi120 hi121 hi122 hi124 hi130 hi131 hi132 hi133 hi142
    rw [hGIx i (by omega) hi130 hi131 hi132 hi133]
    simp only [greedyReady,Function.update_of_ne hi142]
    rw [hTIx i hi121 hi122 hi124]
    simp only [factorReady,Function.update_of_ne hi120,Function.update_of_ne hi142]
    rw [hCIx i (by omega) (by omega) (by omega) (by omega)]
    simp [readyState,Function.update_of_ne hi142,Function.update_of_ne (by omega : i ≠ 105)]
  · intro i hi hi12 hi17 hi200 hi201 hi202
    rw [hGReg i hi hi12 hi17 hi201 hi202]
    change t.registers i = initial.registers i
    rw [hTReg i hi200]
    exact congrFun hCReg i
  · change _ ≤ (K+1)*(13*Nat.clog 2 (p+1)+27)+3*K+20
    nlinarith

theorem coarseProgram_in_caller (before after : Program) (stop : Instruction)
    (p : ℕ) (hp : 0 < p) (r : ℝ) (hRoot : 0 ≤ r) (B base : ℕ)
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hB : initial.indices 140 = B) (hBase : initial.indices 125 = base)
    (hP : initial.registers 11 = (p : ℝ)) (hA : initial.registers 10 = r^p) :
    ∃ steps final, execute (embedProgram before coarseProgram after stop) steps initial = some final ∧
      (embedProgram before coarseProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+60 ∧ final.registers 201 = coarseBinUpper r B ∧
      (∀ a, a < base ∨ base+(Nat.clog 2 (B+6)+1) ≤ a → final.memory a = initial.memory a) ∧
      (∀ i, 106 ≤ i → i ≠ 120 → i ≠ 121 → i ≠ 122 → i ≠ 124 →
        i ≠ 130 → i ≠ 131 → i ≠ 132 → i ≠ 133 → i ≠ 142 → final.indices i = initial.indices i) ∧
      (∀ i, 7 ≤ i → i ≠ 12 → i ≠ 17 → i ≠ 200 → i ≠ 201 → i ≠ 202 →
        final.registers i = initial.registers i) ∧
      steps ≤ (Nat.clog 2 (B+6)+1)*(13*Nat.clog 2 (p+1)+27)+3*Nat.clog 2 (B+6)+20 := by
  obtain ⟨t,final,hRun,hHalt,hPc,hUpper,hMem,hIx,hReg,ht⟩ :=
    coarseProgram_correct p hp r hRoot B base {initial with pc := 0} rfl hB hBase hP hA
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,← hpc]
  have hAll := embedProgram_execute before coarseProgram after stop t {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨t,relocateState before.length final,hAll,
    embedProgram_halt_target before coarseProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hUpper,hMem,hIx,hReg,ht⟩

theorem coarseProgram_bracket (p : ℕ) (hp : 0 < p) (r : ℝ) (B base : ℕ)
    (hSmall : (1/2 : ℝ)^B < r) (hLarge : r ≤ 64) (initial : MachineState)
    (hpc : initial.pc = 0) (hB : initial.indices 140 = B) (hBase : initial.indices 125 = base)
    (hP : initial.registers 11 = (p : ℝ)) (hA : initial.registers 10 = r^p) :
    ∃ steps final, execute coarseProgram steps initial = some final ∧ Halted coarseProgram final ∧
      final.registers 201 = coarseBinUpper r B ∧ final.registers 201 / 2 < r ∧
      r ≤ final.registers 201 ∧ final.registers 201 ≤ 64 ∧
      steps ≤ (Nat.clog 2 (B+6)+1)*(13*Nat.clog 2 (p+1)+27)+3*Nat.clog 2 (B+6)+20 := by
  have hr : 0 < r := (pow_pos (by norm_num : (0 : ℝ) < 1/2) B).trans hSmall
  obtain ⟨t,final,hRun,hHalt,hPc,hUpper,hMem,hIx,hReg,ht⟩ :=
    coarseProgram_correct p hp r hr.le B base initial hpc hB hBase hP hA
  obtain ⟨j,hj,hL,hU,hCap⟩ := coarseBin_certificate r B hSmall hLarge
  exact ⟨t,final,hRun,hHalt,hUpper,by simpa [hUpper] using hL,
    by simpa [hUpper] using hU,by simpa [hUpper] using hCap,ht⟩

/-- Exact source threshold: eta=2^-B/8, with no dropped factor of eight. -/
theorem paper_eta_shift (B : ℕ) : (1/2 : ℝ)^B / 8 = (1/2 : ℝ)^(B+3) := by
  rw [pow_add]
  norm_num
  ring

theorem coarseProgram_paper_bracket (p : ℕ) (hp : 0 < p) (r : ℝ) (paperB base : ℕ)
    (hSmall : (1/2 : ℝ)^paperB / 8 < r) (hLarge : r ≤ 64) (initial : MachineState)
    (hpc : initial.pc = 0) (hB : initial.indices 140 = paperB+3) (hBase : initial.indices 125 = base)
    (hP : initial.registers 11 = (p : ℝ)) (hA : initial.registers 10 = r^p) :
    ∃ steps final, execute coarseProgram steps initial = some final ∧ Halted coarseProgram final ∧
      final.registers 201 = coarseBinUpper r (paperB+3) ∧ final.registers 201 / 2 < r ∧
      r ≤ final.registers 201 ∧ final.registers 201 ≤ 64 ∧
      steps ≤ (Nat.clog 2 (paperB+9)+1)*(13*Nat.clog 2 (p+1)+27)+3*Nat.clog 2 (paperB+9)+20 := by
  have hSmall' : (1/2 : ℝ)^(paperB+3) < r := by simpa only [paper_eta_shift] using hSmall
  simpa only [show paperB+3+6 = paperB+9 by omega] using
    coarseProgram_bracket p hp r (paperB+3) base hSmall' hLarge initial hpc hB hBase hP hA

end NLADyadicCoarseBracketMachine

end
