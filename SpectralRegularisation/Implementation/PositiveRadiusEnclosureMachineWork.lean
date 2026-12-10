module

public import SpectralRegularisation.Implementation.DyadicCoarseBracketMachineWork
public import SpectralRegularisation.Implementation.PositivePowerBisectionMachineWork
public import SpectralRegularisation.Implementation.RadiusEnlargementMachineWork
public import SpectralRegularisation.Implementation.RootRadiusEndpointsWork

@[expose] public section

noncomputable section

set_option maxRecDepth 8192

namespace NLAPositiveRadiusEnclosureMachine

open DeterministicSpectralRegularisation NLARootRadiusNumerics
open NLADyadicRootBracket NLARootRadiusGrid NLARootRadiusEndpoints

def gridSetup : Program := [.indexMul 105 141 141 62,.indexMul 105 105 143 63]
def fineSetup : Program := [.copy 14 201 72,.mul 13 201 15 73]

def enlargementTail : Program := (NLARadiusEnlargementMachine.enlargementProgram.drop 1).map
  (relocateInstruction 110 .halt)

def gridAfter : Program := fineSetup ++
  NLAPositivePowerBisectionMachine.bisectionProgram.map
    (relocateInstruction 73 (.indexToReal 220 141 111)) ++ enlargementTail

def positiveAfter : Program := gridSetup ++ NLANaturalCeilLog.ceilLogProgram.map
  (relocateInstruction 63 (.literal 15 (1/2) 71)) ++ gridAfter

/-- Input140 is paperB+3, input141 is m. All depths, factors, comparisons,
    rho and padded endpoints are computed by this single finite program. -/
def positiveProgram : Program := embedProgram [] NLADyadicCoarseBracketMachine.coarseProgram
  positiveAfter (.indexLiteral 143 (2^37) 61)

def gridBefore : Program := NLADyadicCoarseBracketMachine.coarseProgram.map
  (relocateInstruction 0 (.indexLiteral 143 (2^37) 61)) ++ gridSetup

def fineBefore : Program := gridBefore ++ NLANaturalCeilLog.ceilLogProgram.map
  (relocateInstruction 63 (.literal 15 (1/2) 71)) ++ fineSetup

def enlargementBefore : Program := fineBefore ++
  (NLAPositivePowerBisectionMachine.bisectionProgram.take 37).map
    (relocateInstruction 73 (.indexToReal 220 141 111))

theorem gridBefore_length : gridBefore.length = 63 := by decide
theorem fineBefore_length : fineBefore.length = 73 := by decide
theorem enlargementBefore_length : enlargementBefore.length = 110 := by decide
theorem positiveProgram_length : positiveProgram.length = 120 := by decide

theorem positiveProgram_as_grid : positiveProgram = embedProgram gridBefore NLANaturalCeilLog.ceilLogProgram
    gridAfter (.literal 15 (1/2) 71) := by rfl

theorem positiveProgram_as_bisection : positiveProgram =
    embedProgram fineBefore NLAPositivePowerBisectionMachine.bisectionProgram
      enlargementTail (.indexToReal 220 141 111) := by rfl

theorem positiveProgram_as_enlargement : positiveProgram =
    embedProgram enlargementBefore NLARadiusEnlargementMachine.enlargementProgram [] .halt := by rfl

def gridReady (s : MachineState) : MachineState :=
  {s with
    pc := 63
    indices := Function.update (Function.update s.indices 143 (2^37)) 105
      (s.indices 141*s.indices 141*2^37)}

theorem gridReady_execute (s : MachineState) (hpc : s.pc = 60)
    (hFetch : positiveProgram[s.pc]? = some (.indexLiteral 143 (2^37) 61)) :
    execute positiveProgram 3 s = some (gridReady s) := by
  let started : MachineState := {s with pc := 61,indices := Function.update s.indices 143 (2^37)}
  have hFirst : execute positiveProgram 1 s = some started := by simp [execute,step,hFetch,started]
  have hRest : execute positiveProgram 2 started = some (gridReady s) := by
    simp [execute,step,positiveProgram,embedProgram,List.getElem?_append,
      NLADyadicCoarseBracketMachine.coarseProgram_length,positiveAfter,gridSetup,started,gridReady]
  rw [show 3 = 1+2 by decide,execute_add,hFirst,Option.bind_some]
  exact hRest

def fineReady (s : MachineState) : MachineState :=
  {s with
    pc := 73
    registers := Function.update (Function.update (Function.update s.registers 15 (1/2)) 14 (s.registers 201))
      13 (s.registers 201/2)}

theorem fineReady_execute (s : MachineState) (hpc : s.pc = 70)
    (hFetch : positiveProgram[s.pc]? = some (.literal 15 (1/2) 71)) :
    execute positiveProgram 3 s = some (fineReady s) := by
  let started : MachineState := {s with pc := 71,registers := Function.update s.registers 15 (1/2)}
  have hFirst : execute positiveProgram 1 s = some started := by simp [execute,step,hFetch,started]
  have hRest : execute positiveProgram 2 started = some (fineReady s) := by
    rw [positiveProgram_as_grid]
    simp [execute,step,embedProgram,List.getElem?_append,gridBefore_length,NLANaturalCeilLog.ceilLogProgram_length,
      gridAfter,fineSetup,started,fineReady,div_eq_mul_inv]
  rw [show 3 = 1+2 by decide,execute_add,hFirst,Option.bind_some]
  exact hRest

theorem positiveProgram_correct (p m B base : ℕ) (hp : 0 < p) (hm : 2 ≤ m) (q : ℝ)
    (hSmall : threshold B < q) (hCap : q ≤ 64) (initial : MachineState)
    (hpc : initial.pc = 0) (hB : initial.indices 140 = B+3) (hM : initial.indices 141 = m)
    (hBase : initial.indices 125 = base) (hP : initial.registers 11 = (p : ℝ))
    (hA : initial.registers 10 = q^p) :
    ∃ steps final, execute positiveProgram steps initial = some final ∧ Halted positiveProgram final ∧
      final.pc = 119 ∧ final.registers 13 = (endpoints m B q).1 ∧
      final.registers 14 = (endpoints m B q).2 ∧
      (∀ a, a < base ∨ base+(Nat.clog 2 (B+9)+1) ≤ a → final.memory a = initial.memory a) ∧
      (∀ i, 144 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 225 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ (Nat.clog 2 (B+9)+1)*(13*Nat.clog 2 (p+1)+27)+3*Nat.clog 2 (B+9)+
        gridDepth m*(13*Nat.clog 2 (p+1)+23)+45 := by
  have hq : 0 < q := (pow_pos (by norm_num : (0 : ℝ) < 1/2) (B+3)).trans hSmall
  obtain ⟨tc,c,hCRun,hCStop,hCPc,hCUpper,hCMem,hCIx,hCReg,hCostC⟩ :=
    NLADyadicCoarseBracketMachine.coarseProgram_in_caller [] positiveAfter
      (.indexLiteral 143 (2^37) 61) p hp q hq.le (B+3) base initial hpc hB hBase hP hA
  change execute positiveProgram tc initial = some c at hCRun
  change positiveProgram[c.pc]? = some (.indexLiteral 143 (2^37) 61) at hCStop
  have hCPc60 : c.pc = 60 := by simpa using hCPc
  have hGridStart := gridReady_execute c hCPc60 hCStop
  have hCM : c.indices 141 = m :=
    (hCIx 141 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)).trans hM
  have hGridQ : (gridReady c).indices 105 = 2^37*m^2 := by
    simp [gridReady,hCM,pow_two,Nat.mul_comm]
  obtain ⟨g,hGRun,hGStop,hGPc,hGK,hGP,hGBound,hGPos,hGUpper,hGLeast,hGQ,hGMem,hGReg,hGIx⟩ :=
    NLANaturalCeilLog.ceilLogProgram_in_caller gridBefore gridAfter (.literal 15 (1/2) 71)
      (2^37*m^2) (gridReady c) (by simp [gridReady,gridBefore_length]) hGridQ
  rw [← positiveProgram_as_grid] at hGRun hGStop
  change execute positiveProgram (3*gridDepth m+5) (gridReady c) = some g at hGRun
  have hGPc70 : g.pc = 70 := by simpa [gridBefore_length] using hGPc
  have hFineStart := fineReady_execute g hGPc70 hGStop
  have hGUpper' : g.registers 201 = coarseBinUpper q (B+3) := (congrFun hGReg 201).trans hCUpper
  have hFineL : (fineReady g).registers 13 = coarseBinUpper q (B+3)/2 := by simp [fineReady,hGUpper']
  have hFineU : (fineReady g).registers 14 = coarseBinUpper q (B+3) := by simp [fineReady,hGUpper']
  obtain ⟨j,hj,hLower,hUpper,hUCap⟩ := coarseBin_certificate q (B+3) hSmall hCap
  have hUPos : 0 < coarseBinUpper q (B+3) := hq.trans_le hUpper
  have hFineP : (fineReady g).registers 11 = (p : ℝ) := by
    simpa [fineReady] using (congrFun hGReg 11).trans
      ((hCReg 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hP)
  have hFineA : (fineReady g).registers 10 = q^p := by
    simpa [fineReady] using (congrFun hGReg 10).trans
      ((hCReg 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hA)
  obtain ⟨tb,b,hBRun,hBStop,hBPc,hBL,hBU,hBMem,hBK,hBCount,hBOne,hBIx,hBReg,hCostB⟩ :=
    NLAPositivePowerBisectionMachine.bisectionProgram_in_caller fineBefore enlargementTail
      (.indexToReal 220 141 111) p (gridDepth m) hp q hq.le (fineReady g)
      (by simp [fineReady,fineBefore_length]) hGK hFineP hFineA
      (by rw [hFineL]; positivity) (by rw [hFineL]; exact hLower.le) (by rw [hFineU]; exact hUpper)
  rw [← positiveProgram_as_bisection] at hBRun hBStop
  have hBPc110 : b.pc = 110 := by simpa [fineBefore_length] using hBPc
  have hGM : g.indices 141 = m := by
    simpa [gridReady] using (hGIx 141 (by omega) (by omega) (by omega) (by omega)).trans hCM
  have hBM : b.indices 141 = m := (hBIx 141 (by omega)).trans hGM
  obtain ⟨final,hERun,hEStop,hEPc,hEL,hEU,hEρ,hEβ,hEMem,hEIx,hEReg⟩ :=
    NLARadiusEnlargementMachine.enlargementProgram_in_caller enlargementBefore [] .halt m hm b
      (by simpa [enlargementBefore_length] using hBPc110) hBM
  rw [← positiveProgram_as_enlargement] at hERun hEStop
  have hTrace : execute positiveProgram (tc+3+(3*gridDepth m+5)+3+tb+9) initial = some final := by
    rw [execute_add,execute_add,execute_add,execute_add,execute_add,hCRun,Option.bind_some,
      hGridStart,Option.bind_some,hGRun,Option.bind_some,hFineStart,Option.bind_some,hBRun,Option.bind_some]
    exact hERun
  have hBL' : b.registers 13 = (positiveGrid m B q).1 := by
    simpa only [hFineL,hFineU,positiveGrid] using hBL
  have hBU' : b.registers 14 = (positiveGrid m B q).2 := by
    simpa only [hFineL,hFineU,positiveGrid] using hBU
  refine ⟨tc+3+(3*gridDepth m+5)+3+tb+9,final,hTrace,hEStop,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [enlargementBefore_length] using hEPc
  · simpa only [endpoints,if_neg (not_le.mpr hSmall),Prod.fst,hBL'] using hEL
  · simpa only [endpoints,if_neg (not_le.mpr hSmall),Prod.snd,hBU'] using hEU
  · intro a ha
    rw [congrFun hEMem a,congrFun hBMem a]
    change g.memory a = initial.memory a
    rw [congrFun hGMem a]
    change c.memory a = initial.memory a
    exact hCMem a (by simpa only [show B+3+6 = B+9 by omega] using ha)
  · intro i hi
    rw [congrFun hEIx i,hBIx i (by omega)]
    change g.indices i = initial.indices i
    rw [hGIx i (by omega) (by omega) (by omega) (by omega)]
    simp only [gridReady,Function.update_of_ne (by omega : i ≠ 105),Function.update_of_ne (by omega : i ≠ 143)]
    exact hCIx i (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  · intro i hi
    rw [hEReg i (by simp; omega),hBReg i (by omega)]
    simp only [fineReady,Function.update_of_ne (by omega : i ≠ 13),
      Function.update_of_ne (by omega : i ≠ 14),Function.update_of_ne (by omega : i ≠ 15)]
    rw [congrFun hGReg i]
    exact hCReg i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · have hCostC' : tc ≤ (Nat.clog 2 (B+9)+1)*(13*Nat.clog 2 (p+1)+27)+3*Nat.clog 2 (B+9)+20 := by
      simpa only [show B+3+6 = B+9 by omega] using hCostC
    nlinarith

theorem positiveProgram_in_caller (before after : Program) (stop : Instruction)
    (p m B base : ℕ) (hp : 0 < p) (hm : 2 ≤ m) (q : ℝ)
    (hSmall : threshold B < q) (hCap : q ≤ 64) (initial : MachineState)
    (hpc : initial.pc = before.length) (hB : initial.indices 140 = B+3) (hM : initial.indices 141 = m)
    (hBase : initial.indices 125 = base) (hP : initial.registers 11 = (p : ℝ))
    (hA : initial.registers 10 = q^p) :
    ∃ steps final, execute (embedProgram before positiveProgram after stop) steps initial = some final ∧
      (embedProgram before positiveProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+119 ∧ final.registers 13 = (endpoints m B q).1 ∧
      final.registers 14 = (endpoints m B q).2 ∧
      (∀ a, a < base ∨ base+(Nat.clog 2 (B+9)+1) ≤ a → final.memory a = initial.memory a) ∧
      (∀ i, 144 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 225 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ (Nat.clog 2 (B+9)+1)*(13*Nat.clog 2 (p+1)+27)+3*Nat.clog 2 (B+9)+
        gridDepth m*(13*Nat.clog 2 (p+1)+23)+45 := by
  obtain ⟨t,final,hRun,hHalt,hPc,hL,hU,hMem,hIx,hReg,ht⟩ :=
    positiveProgram_correct p m B base hp hm q hSmall hCap {initial with pc := 0} rfl hB hM hBase hP hA
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,← hpc]
  have hAll := embedProgram_execute before positiveProgram after stop t {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨t,relocateState before.length final,hAll,
    embedProgram_halt_target before positiveProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hL,hU,hMem,hIx,hReg,ht⟩

theorem positiveProgram_enclosure (p m B base : ℕ) (hp : 0 < p) (hm : 2 ≤ m) (q r : ℝ)
    (hSmall : threshold B < q) (hCap : q ≤ 64) (hr : 0 ≤ r)
    (hLower : q/(1+relativeRadiusError m) ≤ r) (hUpper : r ≤ q*(1+relativeRadiusError m))
    (initial : MachineState) (hpc : initial.pc = 0) (hB : initial.indices 140 = B+3)
    (hM : initial.indices 141 = m) (hBase : initial.indices 125 = base)
    (hP : initial.registers 11 = (p : ℝ)) (hA : initial.registers 10 = q^p) :
    ∃ steps final, execute positiveProgram steps initial = some final ∧ Halted positiveProgram final ∧
      0 < final.registers 13 ∧ final.registers 13 ≤ r ∧ r ≤ final.registers 14 ∧
      final.registers 14/final.registers 13 ≤ 1+4*relativeRadiusError m ∧
      (∀ a, a < base ∨ base+(Nat.clog 2 (B+9)+1) ≤ a → final.memory a = initial.memory a) ∧
      steps ≤ (Nat.clog 2 (B+9)+1)*(13*Nat.clog 2 (p+1)+27)+3*Nat.clog 2 (B+9)+
        gridDepth m*(13*Nat.clog 2 (p+1)+23)+45 := by
  obtain ⟨t,final,hRun,hHalt,hPc,hL,hU,hMem,hIx,hReg,ht⟩ :=
    positiveProgram_correct p m B base hp hm q hSmall hCap initial hpc hB hM hBase hP hA
  have hEnclose := endpoints_enclose m B hm q r hr hCap hLower hUpper
  have hWidth := positive_endpoints_width m B hm q hSmall hCap
  exact ⟨t,final,hRun,hHalt,by simpa only [hL] using hWidth.1,
    by simpa only [hL] using hEnclose.1,by simpa only [hU] using hEnclose.2,
    by simpa only [hL,hU] using hWidth.2,hMem,ht⟩

end NLAPositiveRadiusEnclosureMachine

end
