module

public import SpectralRegularisation.Implementation.ResultantScalarFactorMachineWork
public import SpectralRegularisation.Implementation.PolynomialBalancedResultantWork

@[expose] public section

/-! Charged register computation of the normalized high-part resultant lift.
The scanned leading coefficient of the first high polynomial must be nonzero.
Degrees and determinant words are ordinary caller metadata; their eventual
recursive invariants are separate from this finite arithmetic program. -/

noncomputable section
set_option maxRecDepth 16384
namespace NLAPolynomialResultantLiftFactorMachine

open DeterministicSpectralRegularisation
open NLAComplexIntegerPower (naturalPowerProgram)
open NLAResultantScalarFactorMachine (factorProgram word)

def prefixCode : Program := [
  .indexLiteral 1164 0 1,.indexAdd 1130 1160 1164 2,.indexAdd 1131 1160 1164 3]

def deltaStop : Instruction := .indexMul 1120 1160 1160 131
def deltaBridge : Program := [.copy 5 30 132,.copy 7 31 133]
def beforeDelta : Program := embedProgram prefixCode factorProgram deltaBridge deltaStop

def signStop : Instruction := .copy 24 4 166
def signBridge : Program := [
  .copy 25 6 167,.indexAdd 1163 1161 1162 168,.indexMul 1165 1160 1163 169,
  .indexMul 1163 1160 1160 170,.indexAdd 1120 1165 1163 171,
  .literal 5 (-1) 172,.literal 7 0 173]
def beforeSign : Program := embedProgram beforeDelta naturalPowerProgram signBridge signStop

def productStop : Instruction := .mul 8 4 24 206
def productTail : Program := [
  .mul 9 6 25 207,.mul 10 4 25 208,.mul 11 6 24 209,
  .sub 26 8 9 210,.add 27 10 11 211,
  .mul 8 26 28 212,.mul 9 27 29 213,.mul 10 26 29 214,.mul 11 27 28 215,
  .sub 18 8 9 216,.add 19 10 11 217,.halt]
def liftProgram : Program := embedProgram beforeSign naturalPowerProgram productTail productStop

def afterDelta : Program := signBridge++naturalPowerProgram.map (relocateInstruction 173 productStop)++productTail
def afterFactor : Program := deltaBridge++naturalPowerProgram.map (relocateInstruction 133 signStop)++afterDelta

def factorReady (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 1164 0
  let ix := Function.update ix 1130 (s.indices 1160)
  {s with pc := 3,indices := Function.update ix 1131 (s.indices 1160)}

def deltaReady (s : MachineState) : MachineState :=
  let re := Function.update s.registers 5 (s.registers 30)
  {s with
    pc := 133
    registers := Function.update re 7 (s.registers 31)
    indices := Function.update s.indices 1120 (s.indices 1160*s.indices 1160)}

def signExponent (s : MachineState) : ℕ :=
  s.indices 1160*(s.indices 1161+s.indices 1162)+s.indices 1160*s.indices 1160

def signReady (s : MachineState) : MachineState :=
  let re := Function.update s.registers 24 (s.registers 4)
  let re := Function.update re 25 (s.registers 6)
  let re := Function.update re 5 (-1)
  let re := Function.update re 7 0
  let ix := Function.update s.indices 1163 (s.indices 1161+s.indices 1162)
  let ix := Function.update ix 1165 (s.indices 1160*(s.indices 1161+s.indices 1162))
  let ix := Function.update ix 1163 (s.indices 1160*s.indices 1160)
  {s with pc := 173,registers := re,indices := Function.update ix 1120 (signExponent s)}

def productReady (s : MachineState) : MachineState :=
  let re := Function.update s.registers 8 (s.registers 4*s.registers 24)
  let re := Function.update re 9 (s.registers 6*s.registers 25)
  let re := Function.update re 10 (s.registers 4*s.registers 25)
  let re := Function.update re 11 (s.registers 6*s.registers 24)
  let re := Function.update re 26 (s.registers 4*s.registers 24-s.registers 6*s.registers 25)
  let re := Function.update re 27 (s.registers 4*s.registers 25+s.registers 6*s.registers 24)
  let re := Function.update re 8 ((s.registers 4*s.registers 24-s.registers 6*s.registers 25)*s.registers 28)
  let re := Function.update re 9 ((s.registers 4*s.registers 25+s.registers 6*s.registers 24)*s.registers 29)
  let re := Function.update re 10 ((s.registers 4*s.registers 24-s.registers 6*s.registers 25)*s.registers 29)
  let re := Function.update re 11 ((s.registers 4*s.registers 25+s.registers 6*s.registers 24)*s.registers 28)
  let re := Function.update re 18
    ((s.registers 4*s.registers 24-s.registers 6*s.registers 25)*s.registers 28-
     (s.registers 4*s.registers 25+s.registers 6*s.registers 24)*s.registers 29)
  {s with
    pc := 217
    registers := Function.update re 19
      ((s.registers 4*s.registers 24-s.registers 6*s.registers 25)*s.registers 29+
       (s.registers 4*s.registers 25+s.registers 6*s.registers 24)*s.registers 28)}

theorem beforeDelta_length : beforeDelta.length = 133 := by
  simp [beforeDelta,embedProgram,prefixCode,deltaBridge,NLAResultantScalarFactorMachine.factorProgram_length]

theorem beforeSign_length : beforeSign.length = 173 := by
  simp [beforeSign,embedProgram,beforeDelta_length,signBridge,NLAComplexIntegerPower.naturalPowerProgram_length]

theorem liftProgram_length : liftProgram.length = 218 := by
  simp [liftProgram,embedProgram,beforeSign_length,productTail,NLAComplexIntegerPower.naturalPowerProgram_length]

theorem liftProgram_as_factor : liftProgram = embedProgram prefixCode factorProgram afterFactor deltaStop := by
  simp [liftProgram,beforeSign,beforeDelta,afterFactor,afterDelta,embedProgram,
    prefixCode,deltaBridge,signBridge,NLAResultantScalarFactorMachine.factorProgram_length,
    NLAComplexIntegerPower.naturalPowerProgram_length,List.append_assoc]

theorem liftProgram_as_delta : liftProgram = embedProgram beforeDelta naturalPowerProgram afterDelta signStop := by
  simp [liftProgram,beforeSign,afterDelta,embedProgram,beforeDelta_length,signBridge,
    NLAComplexIntegerPower.naturalPowerProgram_length,List.append_assoc]

theorem factorReady_execute (s : MachineState) (hpc : s.pc = 0) :
    execute liftProgram 3 s = some (factorReady s) := by
  rw [liftProgram_as_factor]
  simp [execute,step,embedProgram,prefixCode,factorReady,hpc]

theorem deltaBridge_instruction (i : ℕ) (hi : i < 2) : liftProgram[131+i]? = deltaBridge[i]? := by
  rw [liftProgram_as_factor]
  have h := NLAResultantScalarFactorMachine.getElem_middle
    (prefixCode++factorProgram.map (relocateInstruction 3 deltaStop)) deltaBridge
    (naturalPowerProgram.map (relocateInstruction 133 signStop)++afterDelta) i
    (by simpa [deltaBridge] using hi)
  simpa [embedProgram,afterFactor,prefixCode,NLAResultantScalarFactorMachine.factorProgram_length,
    List.append_assoc] using h

theorem deltaReady_execute (s : MachineState) (hFetch : liftProgram[s.pc]? = some deltaStop) :
    execute liftProgram 3 s = some (deltaReady s) := by
  have h0 := deltaBridge_instruction 0 (by decide)
  have h1 := deltaBridge_instruction 1 (by decide)
  simp [execute,step,hFetch,deltaStop,deltaBridge,h0,h1,deltaReady]

theorem signBridge_instruction (i : ℕ) (hi : i < 7) : liftProgram[166+i]? = signBridge[i]? := by
  rw [liftProgram_as_delta]
  have h := NLAResultantScalarFactorMachine.getElem_middle
    (beforeDelta++naturalPowerProgram.map (relocateInstruction 133 signStop)) signBridge
    (naturalPowerProgram.map (relocateInstruction 173 productStop)++productTail) i
    (by simpa [signBridge] using hi)
  simpa [embedProgram,afterDelta,beforeDelta_length,NLAComplexIntegerPower.naturalPowerProgram_length,
    List.append_assoc] using h

theorem signReady_execute (s : MachineState) (hFetch : liftProgram[s.pc]? = some signStop) :
    execute liftProgram 8 s = some (signReady s) := by
  have h0 := signBridge_instruction 0 (by decide)
  have h1 := signBridge_instruction 1 (by decide)
  have h2 := signBridge_instruction 2 (by decide)
  have h3 := signBridge_instruction 3 (by decide)
  have h4 := signBridge_instruction 4 (by decide)
  have h5 := signBridge_instruction 5 (by decide)
  have h6 := signBridge_instruction 6 (by decide)
  simp [execute,step,hFetch,signStop,signBridge,h0,h1,h2,h3,h4,h5,h6,signReady,signExponent]

theorem productTail_instruction (i : ℕ) : liftProgram[206+i]? = productTail[i]? := by
  have hLength : (beforeSign++naturalPowerProgram.map (relocateInstruction beforeSign.length productStop)).length = 206 := by
    simp [beforeSign_length,NLAComplexIntegerPower.naturalPowerProgram_length]
  unfold liftProgram embedProgram
  rw [List.getElem?_append_right (by rw [hLength];omega),hLength,Nat.add_sub_cancel_left]

theorem productReady_execute (s : MachineState) (hFetch : liftProgram[s.pc]? = some productStop) :
    execute liftProgram 12 s = some (productReady s) := by
  have h0 := productTail_instruction 0
  have h1 := productTail_instruction 1
  have h2 := productTail_instruction 2
  have h3 := productTail_instruction 3
  have h4 := productTail_instruction 4
  have h5 := productTail_instruction 5
  have h6 := productTail_instruction 6
  have h7 := productTail_instruction 7
  have h8 := productTail_instruction 8
  have h9 := productTail_instruction 9
  have h10 := productTail_instruction 10
  simp [execute,step,hFetch,productStop,productTail,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,productReady]

theorem productReady_value (s : MachineState) :
    word (productReady s) 18 19 = word s 4 6*word s 24 25*word s 28 29 := by
  apply Complex.ext <;> simp [word,productReady,Complex.mul_re,Complex.mul_im]

theorem productReady_halted (s : MachineState) : Halted liftProgram (productReady s) := by
  have h := productTail_instruction 11
  simpa [Halted,productReady,productTail] using h

theorem corrected_sign (k a c : ℕ) (alpha beta delta : ℂ) :
    (-1:ℂ)^(k*(a+c)+k*k)*delta^(k*k)*
      ((-1:ℂ)^(k*k)*beta^k/alpha^k) =
      (-1:ℂ)^(k*(a+c))*delta^(k*k)*(beta/alpha)^k := by
  have hEven : (-1:ℂ)^(k*k)*(-1:ℂ)^(k*k) = 1 := by
    rw [←mul_pow]
    simp
  rw [pow_add,div_pow]
  calc
    _ = (-1:ℂ)^(k*(a+c))*delta^(k*k)*(beta^k/alpha^k)*
        ((-1:ℂ)^(k*k)*(-1:ℂ)^(k*k)) := by ring
    _ = _ := by rw [hEven,mul_one]

def liftClock (k a c : ℕ) : ℕ :=
  22*(2*Nat.clog 2 (k+1)+2*Nat.clog 2 (k*k+1)+Nat.clog 2 (k*(a+c)+k*k+1))+117

theorem liftProgram_correct (k a c : ℕ) (initial : MachineState) (hpc : initial.pc = 0)
    (hK : initial.indices 1160 = k) (hA : initial.indices 1161 = a) (hC : initial.indices 1162 = c)
    (hNonzero : word initial 20 21 ≠ 0) :
    ∃ ticks final, execute liftProgram ticks initial = some final ∧ Halted liftProgram final ∧
      final.pc = 217 ∧
      word final 18 19 = (-1:ℂ)^(k*(a+c))*(word initial 30 31)^(k*k)*
        (word initial 22 23/word initial 20 21)^k ∧
      final.memory = initial.memory ∧
      (∀ i, 5 ≤ i → i ≠ 1120 → i ≠ 1130 → i ≠ 1131 → i ≠ 1132 →
        i ≠ 1163 → i ≠ 1164 → i ≠ 1165 → final.indices i = initial.indices i) ∧
      (∀ i, 20 ≤ i → i ≠ 24 → i ≠ 25 → i ≠ 26 → i ≠ 27 → i ≠ 28 → i ≠ 29 →
        final.registers i = initial.registers i) ∧ ticks ≤ liftClock k a c := by
  obtain ⟨tf,v,ef,sf,pcF,valF,memF,ixF,regF,costF⟩ :=
    NLAResultantScalarFactorMachine.factorProgram_in_caller prefixCode afterFactor deltaStop
      k k (factorReady initial) (by simp [factorReady,prefixCode])
      (by simp [factorReady,hK]) (by simp [factorReady,hK]) (by simpa [factorReady,word] using hNonzero)
  rw [←liftProgram_as_factor] at ef sf
  have ixV (i : ℕ) (hi : 5 ≤ i) (hi0 : i ≠ 1120) (hi1 : i ≠ 1130)
      (hi2 : i ≠ 1131) (hi3 : i ≠ 1132) (hi4 : i ≠ 1164) : v.indices i = initial.indices i := by
    rw [ixF i hi hi0 hi3]
    simp [factorReady,Function.update_of_ne hi1,Function.update_of_ne hi2,Function.update_of_ne hi4]
  have vK : v.indices 1160 = k := (ixV 1160 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hK
  have vA : v.indices 1161 = a := (ixV 1161 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hA
  have vC : v.indices 1162 = c := (ixV 1162 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hC
  have vDelta : word v 30 31 = word initial 30 31 := by
    simp only [word]
    rw [regF 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      regF 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    rfl
  have valF' : word v 28 29 = (-1:ℂ)^(k*k)*(word initial 22 23)^k/(word initial 20 21)^k := by
    simpa [factorReady,word] using valF
  obtain ⟨td,w,ed,sd,pcD,costD,valD,natD,fuelD,resD,widthD,memD,ixD,baseReD,baseImD,regD⟩ :=
    NLAComplexIntegerPower.naturalPowerProgram_in_caller beforeDelta afterDelta signStop (k*k)
      (deltaReady v) (by simp [deltaReady,beforeDelta_length]) (by simp [deltaReady,vK])
  rw [←liftProgram_as_delta] at ed sd
  have deltaValue : word w 4 6 = (word initial 30 31)^(k*k) := by
    have hb : NLAComplexIntegerPower.inputValue (deltaReady v) = word v 30 31 := by
      simp [NLAComplexIntegerPower.inputValue,deltaReady,word]
    rw [hb,vDelta] at valD
    exact valD
  have wK : w.indices 1160 = k := by simpa [deltaReady,vK] using ixD 1160 (by decide)
  have wA : w.indices 1161 = a := by simpa [deltaReady,vA] using ixD 1161 (by decide)
  have wC : w.indices 1162 = c := by simpa [deltaReady,vC] using ixD 1162 (by decide)
  obtain ⟨ts,u,es,ss,pcS,costS,valS,natS,fuelS,resS,widthS,memS,ixS,baseReS,baseImS,regS⟩ :=
    NLAComplexIntegerPower.naturalPowerProgram_in_caller beforeSign productTail productStop (k*(a+c)+k*k)
      (signReady w) (by simp [signReady,beforeSign_length]) (by simp [signReady,signExponent,wK,wA,wC])
  change execute liftProgram ts (signReady w) = some u at es
  change liftProgram[u.pc]? = some productStop at ss
  have signValue : word u 4 6 = (-1:ℂ)^(k*(a+c)+k*k) := by
    have hb : NLAComplexIntegerPower.inputValue (signReady w) = (-1:ℂ) := by
      apply Complex.ext <;> simp [NLAComplexIntegerPower.inputValue,signReady]
    rw [hb] at valS
    exact valS
  have deltaSaved : word u 24 25 = (word initial 30 31)^(k*k) := by
    rw [NLAResultantScalarFactorMachine.word_frame (signReady w) u regS 24 25 (by decide) (by decide)]
    simpa [signReady,word] using deltaValue
  have factorSaved : word u 28 29 = (-1:ℂ)^(k*k)*(word initial 22 23)^k/(word initial 20 21)^k := by
    rw [NLAResultantScalarFactorMachine.word_frame (signReady w) u regS 28 29 (by decide) (by decide)]
    have hw : word w 28 29 = word v 28 29 := by
      rw [NLAResultantScalarFactorMachine.word_frame (deltaReady v) w regD 28 29 (by decide) (by decide)]
      simp [deltaReady,word]
    simpa [signReady,word] using hw.trans valF'
  have e0 := factorReady_execute initial hpc
  have e1 := NLAScalarTrialSelector.execute_trans _ 3 tf initial _ v e0 ef
  have e2 := NLAScalarTrialSelector.execute_trans _ (3+tf) 3 initial v _ e1 (deltaReady_execute v sf)
  have e3 := NLAScalarTrialSelector.execute_trans _ (3+tf+3) td initial _ w e2 ed
  have e4 := NLAScalarTrialSelector.execute_trans _ (3+tf+3+td) 8 initial w _ e3 (signReady_execute w sd)
  have e5 := NLAScalarTrialSelector.execute_trans _ (3+tf+3+td+8) ts initial _ u e4 es
  have e6 := NLAScalarTrialSelector.execute_trans _ (3+tf+3+td+8+ts) 12 initial u _ e5 (productReady_execute u ss)
  refine ⟨_,productReady u,e6,productReady_halted u,rfl,?_,memS.trans (memD.trans memF),?_,?_,?_⟩
  · rw [productReady_value,signValue,deltaSaved,factorSaved,corrected_sign]
  · intro i hi hi1120 hi1130 hi1131 hi1132 hi1163 hi1164 hi1165
    change u.indices i = initial.indices i
    rw [ixS i hi]
    simp only [signReady,Function.update_of_ne hi1120,Function.update_of_ne hi1163,Function.update_of_ne hi1165]
    rw [ixD i hi]
    simp only [deltaReady,Function.update_of_ne hi1120]
    exact ixV i hi hi1120 hi1130 hi1131 hi1132 hi1164
  · intro i hi hi24 hi25 hi26 hi27 hi28 hi29
    have hi5 : i ≠ 5 := by omega
    have hi7 : i ≠ 7 := by omega
    have hi8 : i ≠ 8 := by omega
    have hi9 : i ≠ 9 := by omega
    have hi10 : i ≠ 10 := by omega
    have hi11 : i ≠ 11 := by omega
    have hi18 : i ≠ 18 := by omega
    have hi19 : i ≠ 19 := by omega
    simp only [productReady,Function.update_of_ne hi19,Function.update_of_ne hi18,
      Function.update_of_ne hi11,Function.update_of_ne hi10,Function.update_of_ne hi9,
      Function.update_of_ne hi8,Function.update_of_ne hi26,Function.update_of_ne hi27]
    rw [regS i (by omega)]
    simp only [signReady,Function.update_of_ne hi7,Function.update_of_ne hi5,
      Function.update_of_ne hi25,Function.update_of_ne hi24]
    rw [regD i (by omega)]
    simp only [deltaReady,Function.update_of_ne hi7,Function.update_of_ne hi5]
    exact regF i (by omega) hi24 hi25 hi26 hi27 hi28 hi29
  · dsimp [liftClock]
    omega

theorem liftProgram_in_caller (before after : Program) (stop : Instruction)
    (k a c : ℕ) (initial : MachineState) (hpc : initial.pc = before.length)
    (hK : initial.indices 1160 = k) (hA : initial.indices 1161 = a) (hC : initial.indices 1162 = c)
    (hNonzero : word initial 20 21 ≠ 0) :
    ∃ ticks final, execute (embedProgram before liftProgram after stop) ticks initial = some final ∧
      (embedProgram before liftProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+217 ∧
      word final 18 19 = (-1:ℂ)^(k*(a+c))*(word initial 30 31)^(k*k)*
        (word initial 22 23/word initial 20 21)^k ∧
      final.memory = initial.memory ∧
      (∀ i, 5 ≤ i → i ≠ 1120 → i ≠ 1130 → i ≠ 1131 → i ≠ 1132 →
        i ≠ 1163 → i ≠ 1164 → i ≠ 1165 → final.indices i = initial.indices i) ∧
      (∀ i, 20 ≤ i → i ≠ 24 → i ≠ 25 → i ≠ 26 → i ≠ 27 → i ≠ 28 → i ≠ 29 →
        final.registers i = initial.registers i) ∧ ticks ≤ liftClock k a c := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hValue,hMem,hIx,hReal,hCost⟩ :=
    liftProgram_correct k a c {initial with pc := 0} rfl hK hA hC hNonzero
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before liftProgram after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before liftProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hValue,hMem,hIx,hReal,hCost⟩

theorem liftProgram_for_polynomials (k : ℕ) (f g : Polynomial ℂ)
    (T : NLAPolynomialHalfGcdAlgebra.Transform ℂ) (hf : f ≠ 0)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hK : initial.indices 1160 = k) (hA : initial.indices 1161 = f.natDegree)
    (hC : initial.indices 1162 = (NLAPolynomialHalfGcdAlgebra.act T f g).1.natDegree)
    (hAlpha : word initial 20 21 = f.leadingCoeff)
    (hBeta : word initial 22 23 = (NLAPolynomialHalfGcdAlgebra.act T f g).1.leadingCoeff)
    (hDelta : word initial 30 31 = (NLAPolynomialHalfGcdAlgebra.determinant T).coeff 0) :
    ∃ ticks final, execute liftProgram ticks initial = some final ∧ Halted liftProgram final ∧
      final.pc = 217 ∧ word final 18 19 = NLAPolynomialBalancedResultant.liftFactor k f g T ∧
      final.memory = initial.memory ∧
      (∀ i, 5 ≤ i → i ≠ 1120 → i ≠ 1130 → i ≠ 1131 → i ≠ 1132 →
        i ≠ 1163 → i ≠ 1164 → i ≠ 1165 → final.indices i = initial.indices i) ∧
      (∀ i, 20 ≤ i → i ≠ 24 → i ≠ 25 → i ≠ 26 → i ≠ 27 → i ≠ 28 → i ≠ 29 →
        final.registers i = initial.registers i) ∧
      ticks ≤ liftClock k f.natDegree (NLAPolynomialHalfGcdAlgebra.act T f g).1.natDegree := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hValue,hMem,hIx,hReal,hCost⟩ :=
    liftProgram_correct k f.natDegree (NLAPolynomialHalfGcdAlgebra.act T f g).1.natDegree
      initial hpc hK hA hC (by rw [hAlpha];exact Polynomial.leadingCoeff_ne_zero.mpr hf)
  refine ⟨ticks,final,hRun,hHalt,hPc,?_,hMem,hIx,hReal,hCost⟩
  simpa only [NLAPolynomialBalancedResultant.liftFactor,hAlpha,hBeta,hDelta] using hValue

end NLAPolynomialResultantLiftFactorMachine
end
