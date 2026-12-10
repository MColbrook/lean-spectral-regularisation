module

public import SpectralRegularisation.Implementation.ComplexIntegerPowerWork

@[expose] public section

/-! A charged normalized resultant step factor. Ordinary exponent metadata and
complex leading words are inputs; polynomial scanning is a separate client. -/

noncomputable section
set_option maxRecDepth 16384

namespace NLAResultantScalarFactorMachine

open DeterministicSpectralRegularisation NLAComplexIntegerPower

def word (s : MachineState) (re im : ℕ) : ℂ := ⟨s.registers re,s.registers im⟩

def initialCode : Program := [
  .indexLiteral 1132 0 1,.indexAdd 1120 1130 1132 2,.copy 5 22 3,.copy 7 23 4]

def secondStop : Instruction := .copy 24 4 (4+naturalPowerProgram.length)
def secondBridge : Program := [
  .copy 25 6 (5+naturalPowerProgram.length),.copy 5 20 (6+naturalPowerProgram.length),
  .copy 7 21 (7+naturalPowerProgram.length),.indexAdd 1120 1131 1132 (8+naturalPowerProgram.length)]

def beforeSecond : Program := initialCode ++
  naturalPowerProgram.map (relocateInstruction 4 secondStop) ++ secondBridge

def thirdStop : Instruction := .copy 26 4 (8+2*naturalPowerProgram.length)
def thirdBridge : Program := [
  .copy 27 6 (9+2*naturalPowerProgram.length),.literal 5 (-1) (10+2*naturalPowerProgram.length),
  .literal 7 0 (11+2*naturalPowerProgram.length),
  .indexMul 1120 1130 1131 (12+2*naturalPowerProgram.length)]

def beforeThird : Program := beforeSecond ++
  naturalPowerProgram.map (relocateInstruction (8+naturalPowerProgram.length) thirdStop) ++ thirdBridge

def arithmeticStart : ℕ := 11+3*naturalPowerProgram.length
def arithmeticStop : Instruction := .mul 8 4 24 (arithmeticStart+1)
def arithmeticTail : Program := [
  .mul 9 6 25 (arithmeticStart+2),.mul 10 4 25 (arithmeticStart+3),
  .mul 11 6 24 (arithmeticStart+4),.sub 28 8 9 (arithmeticStart+5),
  .add 29 10 11 (arithmeticStart+6),.mul 0 26 26 (arithmeticStart+7),
  .mul 1 27 27 (arithmeticStart+8),.add 0 0 1 (arithmeticStart+9),
  .mul 8 28 26 (arithmeticStart+10),.mul 9 29 27 (arithmeticStart+11),
  .mul 10 29 26 (arithmeticStart+12),.mul 11 28 27 (arithmeticStart+13),
  .add 28 8 9 (arithmeticStart+14),.sub 29 10 11 (arithmeticStart+15),
  .div 28 28 0 (arithmeticStart+16),.div 29 29 0 (arithmeticStart+17),.halt]

def factorProgram : Program := embedProgram beforeThird naturalPowerProgram arithmeticTail arithmeticStop

def afterSecond : Program := thirdBridge ++
  naturalPowerProgram.map (relocateInstruction (12+2*naturalPowerProgram.length) arithmeticStop) ++ arithmeticTail

def afterFirst : Program := secondBridge ++
  naturalPowerProgram.map (relocateInstruction (8+naturalPowerProgram.length) thirdStop) ++ afterSecond

def initialState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 1132 0
  let ix := Function.update ix 1120 (s.indices 1130)
  let re := Function.update s.registers 5 (s.registers 22)
  {s with pc := 4,indices := ix,registers := Function.update re 7 (s.registers 23)}

def secondState (s : MachineState) : MachineState :=
  let re := Function.update s.registers 24 (s.registers 4)
  let re := Function.update re 25 (s.registers 6)
  let re := Function.update re 5 (s.registers 20)
  let re := Function.update re 7 (s.registers 21)
  {s with
    pc := 8+naturalPowerProgram.length
    registers := re
    indices := Function.update s.indices 1120 (s.indices 1131)}

def thirdState (s : MachineState) : MachineState :=
  let re := Function.update s.registers 26 (s.registers 4)
  let re := Function.update re 27 (s.registers 6)
  let re := Function.update re 5 (-1)
  let re := Function.update re 7 0
  {s with
    pc := 12+2*naturalPowerProgram.length
    registers := re
    indices := Function.update s.indices 1120 (s.indices 1130*s.indices 1131)}

def productRe (s : MachineState) : ℝ := s.registers 4*s.registers 24-s.registers 6*s.registers 25
def productIm (s : MachineState) : ℝ := s.registers 4*s.registers 25+s.registers 6*s.registers 24
def denominator (s : MachineState) : ℝ := s.registers 26*s.registers 26+s.registers 27*s.registers 27

def arithmeticState (s : MachineState) : MachineState :=
  let re := Function.update s.registers 0 (denominator s)
  let re := Function.update re 1 (s.registers 27*s.registers 27)
  let re := Function.update re 8 (productRe s*s.registers 26)
  let re := Function.update re 9 (productIm s*s.registers 27)
  let re := Function.update re 10 (productIm s*s.registers 26)
  let re := Function.update re 11 (productRe s*s.registers 27)
  let re := Function.update re 28 ((productRe s*s.registers 26+productIm s*s.registers 27)/denominator s)
  {s with
    pc := arithmeticStart+17
    registers := Function.update re 29 ((productIm s*s.registers 26-productRe s*s.registers 27)/denominator s)}

theorem beforeSecond_length : beforeSecond.length = 8+naturalPowerProgram.length := by
  simp [beforeSecond,initialCode,secondBridge]
  omega

theorem beforeThird_length : beforeThird.length = 12+2*naturalPowerProgram.length := by
  simp [beforeThird,beforeSecond_length,thirdBridge]
  omega

theorem factorProgram_length : factorProgram.length = 128 := by
  simp [factorProgram,embedProgram,beforeThird_length,arithmeticTail,naturalPowerProgram_length]

theorem program_as_first : factorProgram =
    embedProgram initialCode naturalPowerProgram afterFirst secondStop := by
  simp only [factorProgram,embedProgram,beforeThird_length]
  simp [beforeThird,beforeSecond,afterFirst,afterSecond,initialCode,List.append_assoc]

theorem program_as_second : factorProgram =
    embedProgram beforeSecond naturalPowerProgram afterSecond thirdStop := by
  simp only [factorProgram,embedProgram,beforeThird_length,beforeSecond_length]
  simp [beforeThird,afterSecond,List.append_assoc]

theorem initial_execute (s : MachineState) (hpc : s.pc = 0) :
    execute factorProgram 4 s = some (initialState s) := by
  rw [program_as_first]
  simp [execute,step,embedProgram,initialCode,initialState,hpc]

theorem getElem_middle {α : Type*} (before middle after : List α) (i : ℕ) (hi : i < middle.length) :
    (before++middle++after)[before.length+i]? = middle[i]? := by
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

theorem second_instruction (j : ℕ) (hj : j < secondBridge.length) :
    factorProgram[4+naturalPowerProgram.length+j]? = secondBridge[j]? := by
  rw [program_as_first]
  have h := getElem_middle (initialCode++naturalPowerProgram.map (relocateInstruction 4 secondStop))
    secondBridge (naturalPowerProgram.map (relocateInstruction (8+naturalPowerProgram.length) thirdStop)++afterSecond)
    j hj
  simpa only [embedProgram,afterFirst,List.append_assoc,List.length_append,List.length_map,
    show initialCode.length = 4 by decide] using h

theorem third_instruction (j : ℕ) (hj : j < thirdBridge.length) :
    factorProgram[8+2*naturalPowerProgram.length+j]? = thirdBridge[j]? := by
  rw [program_as_second]
  have h := getElem_middle (beforeSecond++naturalPowerProgram.map
    (relocateInstruction (8+naturalPowerProgram.length) thirdStop)) thirdBridge
    (naturalPowerProgram.map (relocateInstruction (12+2*naturalPowerProgram.length) arithmeticStop)++arithmeticTail)
    j hj
  simpa only [embedProgram,afterSecond,List.append_assoc,List.length_append,List.length_map,
    beforeSecond_length,Nat.two_mul,Nat.add_assoc] using h

theorem second_execute (s : MachineState) (hZero : s.indices 1132 = 0)
    (hStop : factorProgram[s.pc]? = some secondStop) :
    execute factorProgram 5 s = some (secondState s) := by
  have h1 := second_instruction 0 (by decide)
  have h2 := second_instruction 1 (by decide)
  have h3 := second_instruction 2 (by decide)
  have h4 := second_instruction 3 (by decide)
  simp only [naturalPowerProgram_length] at h1 h2 h3 h4
  simp [execute,step,hStop,secondStop,h1,h2,h3,h4,secondBridge,hZero,secondState,naturalPowerProgram_length]

theorem third_execute (s : MachineState) (hStop : factorProgram[s.pc]? = some thirdStop) :
    execute factorProgram 5 s = some (thirdState s) := by
  have h1 := third_instruction 0 (by decide)
  have h2 := third_instruction 1 (by decide)
  have h3 := third_instruction 2 (by decide)
  have h4 := third_instruction 3 (by decide)
  simp only [naturalPowerProgram_length] at h1 h2 h3 h4
  simp [execute,step,hStop,thirdStop,h1,h2,h3,h4,thirdBridge,thirdState,naturalPowerProgram_length]

theorem denominator_ne_zero (s : MachineState) (h : word s 26 27 ≠ 0) : denominator s ≠ 0 := by
  intro hZero
  have hr : s.registers 26 = 0 := by dsimp [denominator] at hZero; nlinarith [sq_nonneg (s.registers 27)]
  have hi : s.registers 27 = 0 := by dsimp [denominator] at hZero; nlinarith [sq_nonneg (s.registers 26)]
  apply h
  apply Complex.ext <;> simp [word,hr,hi]

theorem arithmetic_value (s : MachineState) :
    word (arithmeticState s) 28 29 = word s 4 6*word s 24 25/word s 26 27 := by
  apply Complex.ext <;>
    simp [word,arithmeticState,productRe,productIm,denominator,Complex.div_re,Complex.div_im,
      Complex.mul_re,Complex.mul_im,Complex.normSq_apply] <;> ring

theorem tail_instruction (j : ℕ) : factorProgram[111+j]? = arithmeticTail[j]? := by
  have hLength : (beforeThird++naturalPowerProgram.map (relocateInstruction beforeThird.length arithmeticStop)).length = 111 := by
    simp [beforeThird_length,naturalPowerProgram_length]
  unfold factorProgram embedProgram
  rw [List.getElem?_append_right (by rw [hLength]; omega),hLength,Nat.add_sub_cancel_left]

theorem arithmetic_execute (s : MachineState)
    (hStop : factorProgram[s.pc]? = some arithmeticStop) (hDen : denominator s ≠ 0) :
    execute factorProgram 17 s = some (arithmeticState s) := by
  have hD : s.registers 26*s.registers 26+s.registers 27*s.registers 27 ≠ 0 := hDen
  have h0 := tail_instruction 0
  have h1 := tail_instruction 1
  have h2 := tail_instruction 2
  have h3 := tail_instruction 3
  have h4 := tail_instruction 4
  have h5 := tail_instruction 5
  have h6 := tail_instruction 6
  have h7 := tail_instruction 7
  have h8 := tail_instruction 8
  have h9 := tail_instruction 9
  have h10 := tail_instruction 10
  have h11 := tail_instruction 11
  have h12 := tail_instruction 12
  have h13 := tail_instruction 13
  have h14 := tail_instruction 14
  have h15 := tail_instruction 15
  simp only [arithmeticTail,arithmeticStart,naturalPowerProgram_length] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  simp [execute,step,hStop,arithmeticStop,arithmeticStart,naturalPowerProgram_length,
    h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,
    arithmeticState,productRe,productIm,denominator,hD]
  funext i
  by_cases hi : i ∈ ([0,1,8,9,10,11,28,29] : List ℕ)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · simp_all

theorem arithmetic_halted (s : MachineState) : Halted factorProgram (arithmeticState s) := by
  have h := tail_instruction 16
  simpa [Halted,arithmeticState,arithmeticTail,arithmeticStart,naturalPowerProgram_length] using h

theorem word_frame (old new : MachineState)
    (hFrame : ∀ i, 12 ≤ i → new.registers i = old.registers i)
    (re im : ℕ) (hRe : 12 ≤ re) (hIm : 12 ≤ im) : word new re im = word old re im := by
  apply Complex.ext <;> simp [word,hFrame re hRe,hFrame im hIm]

theorem factorProgram_correct (n m : ℕ) (initial : MachineState) (hpc : initial.pc = 0)
    (hN : initial.indices 1130 = n) (hM : initial.indices 1131 = m)
    (hNonzero : word initial 20 21 ≠ 0) :
    ∃ steps final, execute factorProgram steps initial = some final ∧ Halted factorProgram final ∧
      final.pc = 127 ∧
      word final 28 29 = (-1:ℂ)^(n*m)*(word initial 22 23)^n/(word initial 20 21)^m ∧
      final.memory = initial.memory ∧
      (∀ i, 5 ≤ i → i ≠ 1120 → i ≠ 1132 → final.indices i = initial.indices i) ∧
      (∀ i, 12 ≤ i → i ≠ 24 → i ≠ 25 → i ≠ 26 → i ≠ 27 → i ≠ 28 → i ≠ 29 →
        final.registers i = initial.registers i) ∧
      steps ≤ 22*(Nat.clog 2 (n+1)+Nat.clog 2 (m+1)+Nat.clog 2 (n*m+1))+67 := by
  have eSetup := initial_execute initial hpc
  obtain ⟨t1,s1,e1,stop1,pc1,cost1,pow1,nat1,fuel1,res1,width1,mem1,ix1,baseRe1,baseIm1,reg1⟩ :=
    naturalPowerProgram_in_caller initialCode afterFirst secondStop n (initialState initial)
      (by simp [initialState,initialCode]) (by simp [initialState,hN])
  rw [←program_as_first] at e1 stop1
  have hPow1 : word s1 4 6 = (word initial 22 23)^n := by
    simpa [word,accumulatorValue,inputValue,initialState] using pow1
  have hN1 : s1.indices 1130 = n := by simpa [initialState,hN] using ix1 1130 (by decide)
  have hM1 : s1.indices 1131 = m := by simpa [initialState,hM] using ix1 1131 (by decide)
  have hZero1 : s1.indices 1132 = 0 := by simpa [initialState] using ix1 1132 (by decide)
  have hAlpha1 : word s1 20 21 = word initial 20 21 := by
    rw [word_frame (initialState initial) s1 reg1 20 21 (by decide) (by decide)]
    simp [word,initialState]
  have eSecond := second_execute s1 hZero1 stop1
  obtain ⟨t2,s2,e2,stop2,pc2,cost2,pow2,nat2,fuel2,res2,width2,mem2,ix2,baseRe2,baseIm2,reg2⟩ :=
    naturalPowerProgram_in_caller beforeSecond afterSecond thirdStop m (secondState s1)
      (by simp [secondState,beforeSecond_length]) (by simp [secondState,hM1])
  rw [←program_as_second] at e2 stop2
  have hPow2 : word s2 4 6 = (word initial 20 21)^m := by
    have hBase : inputValue (secondState s1) = word s1 20 21 := by simp [inputValue,secondState,word]
    rw [hBase,hAlpha1] at pow2
    exact pow2
  have hBeta2 : word s2 24 25 = (word initial 22 23)^n := by
    rw [word_frame (secondState s1) s2 reg2 24 25 (by decide) (by decide)]
    simpa [secondState,word] using hPow1
  have hN2 : s2.indices 1130 = n := by simpa [secondState,hN1] using ix2 1130 (by decide)
  have hM2 : s2.indices 1131 = m := by simpa [secondState,hM1] using ix2 1131 (by decide)
  have eThird := third_execute s2 stop2
  obtain ⟨t3,s3,e3,stop3,pc3,cost3,pow3,nat3,fuel3,res3,width3,mem3,ix3,baseRe3,baseIm3,reg3⟩ :=
    naturalPowerProgram_in_caller beforeThird arithmeticTail arithmeticStop (n*m) (thirdState s2)
      (by simp [thirdState,beforeThird_length]) (by simp [thirdState,hN2,hM2])
  change execute factorProgram t3 (thirdState s2) = some s3 at e3
  change factorProgram[s3.pc]? = some arithmeticStop at stop3
  have hPow3 : word s3 4 6 = (-1:ℂ)^(n*m) := by
    have hBase : inputValue (thirdState s2) = (-1:ℂ) := by
      apply Complex.ext <;> simp [inputValue,thirdState]
    rw [hBase] at pow3
    exact pow3
  have hBeta3 : word s3 24 25 = (word initial 22 23)^n := by
    rw [word_frame (thirdState s2) s3 reg3 24 25 (by decide) (by decide)]
    simpa [thirdState,word] using hBeta2
  have hAlpha3 : word s3 26 27 = (word initial 20 21)^m := by
    rw [word_frame (thirdState s2) s3 reg3 26 27 (by decide) (by decide)]
    simpa [thirdState,word] using hPow2
  have hDen : denominator s3 ≠ 0 := denominator_ne_zero s3 (by rw [hAlpha3]; exact pow_ne_zero _ hNonzero)
  have eArithmetic := arithmetic_execute s3 stop3 hDen
  have e01 := NLAScalarTrialSelector.execute_trans _ 4 t1 initial _ s1 eSetup e1
  have e02 := NLAScalarTrialSelector.execute_trans _ (4+t1) 5 initial s1 _ e01 eSecond
  have e03 := NLAScalarTrialSelector.execute_trans _ (4+t1+5) t2 initial _ s2 e02 e2
  have e04 := NLAScalarTrialSelector.execute_trans _ (4+t1+5+t2) 5 initial s2 _ e03 eThird
  have e05 := NLAScalarTrialSelector.execute_trans _ (4+t1+5+t2+5) t3 initial _ s3 e04 e3
  have eAll := NLAScalarTrialSelector.execute_trans _ (4+t1+5+t2+5+t3) 17 initial s3 _ e05 eArithmetic
  refine ⟨_,arithmeticState s3,eAll,arithmetic_halted s3,?_,?_,?_,?_,?_,by omega⟩
  · simp [arithmeticState,arithmeticStart,naturalPowerProgram_length]
  · rw [arithmetic_value,hPow3,hBeta3,hAlpha3]
  · exact mem3.trans (mem2.trans mem1)
  · intro i hi hi1120 hi1132
    change s3.indices i = initial.indices i
    rw [ix3 i hi]
    simp only [thirdState,Function.update_of_ne hi1120]
    rw [ix2 i hi]
    simp only [secondState,Function.update_of_ne hi1120]
    rw [ix1 i hi]
    simp [initialState,Function.update_of_ne hi1120,Function.update_of_ne hi1132]
  · intro i hi hi24 hi25 hi26 hi27 hi28 hi29
    have hi0 : i ≠ 0 := by omega
    have hi1 : i ≠ 1 := by omega
    have hi5 : i ≠ 5 := by omega
    have hi7 : i ≠ 7 := by omega
    have hi8 : i ≠ 8 := by omega
    have hi9 : i ≠ 9 := by omega
    have hi10 : i ≠ 10 := by omega
    have hi11 : i ≠ 11 := by omega
    simp only [arithmeticState,Function.update_of_ne hi29,Function.update_of_ne hi28,
      Function.update_of_ne hi11,Function.update_of_ne hi10,Function.update_of_ne hi9,
      Function.update_of_ne hi8,Function.update_of_ne hi1,Function.update_of_ne hi0]
    rw [reg3 i (by omega)]
    simp only [thirdState,Function.update_of_ne hi7,Function.update_of_ne hi5,
      Function.update_of_ne hi27,Function.update_of_ne hi26]
    rw [reg2 i (by omega)]
    simp only [secondState,Function.update_of_ne hi7,Function.update_of_ne hi5,
      Function.update_of_ne hi25,Function.update_of_ne hi24]
    rw [reg1 i (by omega)]
    simp [initialState,Function.update_of_ne hi5,Function.update_of_ne hi7]

theorem factorProgram_in_caller (before after : Program) (stop : Instruction)
    (n m : ℕ) (initial : MachineState) (hpc : initial.pc = before.length)
    (hN : initial.indices 1130 = n) (hM : initial.indices 1131 = m)
    (hNonzero : word initial 20 21 ≠ 0) :
    ∃ steps final, execute (embedProgram before factorProgram after stop) steps initial = some final ∧
      (embedProgram before factorProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+127 ∧
      word final 28 29 = (-1:ℂ)^(n*m)*(word initial 22 23)^n/(word initial 20 21)^m ∧
      final.memory = initial.memory ∧
      (∀ i, 5 ≤ i → i ≠ 1120 → i ≠ 1132 → final.indices i = initial.indices i) ∧
      (∀ i, 12 ≤ i → i ≠ 24 → i ≠ 25 → i ≠ 26 → i ≠ 27 → i ≠ 28 → i ≠ 29 →
        final.registers i = initial.registers i) ∧
      steps ≤ 22*(Nat.clog 2 (n+1)+Nat.clog 2 (m+1)+Nat.clog 2 (n*m+1))+67 := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hValue,hMem,hIx,hReal,hCost⟩ :=
    factorProgram_correct n m {initial with pc := 0} rfl hN hM hNonzero
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before factorProgram after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before factorProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hValue,hMem,hIx,hReal,hCost⟩

end NLAResultantScalarFactorMachine

end
