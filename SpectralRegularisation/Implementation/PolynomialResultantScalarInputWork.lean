module

public import SpectralRegularisation.Implementation.ResultantScalarFactorMachineWork
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

/-! Ordinary coefficient tables, rather than prepared degrees or leading words,
as inputs to the normalized resultant-factor primitive. -/

noncomputable section
set_option maxRecDepth 16384

namespace NLAPolynomialResultantScalarInput

open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAResultantScalarFactorMachine Polynomial

def initialCode : Program := [
  .indexLiteral 1144 0 1,.indexAdd 0 1140 1144 2,.indexAdd 15 1142 1144 3]

def secondStop : Instruction := .copy 20 8 (3+degreeProgram.length)
def secondBridge : Program := [
  .copy 21 9 (4+degreeProgram.length),.indexAdd 1130 1 1144 (5+degreeProgram.length),
  .indexAdd 0 1141 1144 (6+degreeProgram.length),.indexAdd 15 1143 1144 (7+degreeProgram.length)]

def beforeSecond : Program := initialCode ++
  degreeProgram.map (relocateInstruction 3 secondStop) ++ secondBridge

def factorStop : Instruction := .copy 22 8 (7+2*degreeProgram.length)
def factorBridge : Program := [
  .copy 23 9 (8+2*degreeProgram.length),.indexAdd 1131 1 1144 (9+2*degreeProgram.length)]

def beforeFactor : Program := beforeSecond ++
  degreeProgram.map (relocateInstruction (7+degreeProgram.length) factorStop) ++ factorBridge

def scalarInputProgram : Program := embedProgram beforeFactor factorProgram [] .halt

def afterSecond : Program := factorBridge ++
  factorProgram.map (relocateInstruction (9+2*degreeProgram.length) .halt)

def afterFirst : Program := secondBridge ++
  degreeProgram.map (relocateInstruction (7+degreeProgram.length) factorStop) ++ afterSecond

def initialState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 1144 0
  let ix := Function.update ix 0 (s.indices 1140)
  {s with pc := 3,indices := Function.update ix 15 (s.indices 1142)}

def secondState (s : MachineState) : MachineState :=
  let re := Function.update s.registers 20 (s.registers 8)
  let re := Function.update re 21 (s.registers 9)
  let ix := Function.update s.indices 1130 (s.indices 1)
  let ix := Function.update ix 0 (s.indices 1141)
  {s with
    pc := 7+degreeProgram.length
    registers := re
    indices := Function.update ix 15 (s.indices 1143)}

def factorState (s : MachineState) : MachineState :=
  let re := Function.update s.registers 22 (s.registers 8)
  let re := Function.update re 23 (s.registers 9)
  {s with
    pc := 9+2*degreeProgram.length
    registers := re
    indices := Function.update s.indices 1131 (s.indices 1)}

theorem beforeSecond_length : beforeSecond.length = 7+degreeProgram.length := by
  simp [beforeSecond,initialCode,secondBridge]
  omega

theorem beforeFactor_length : beforeFactor.length = 9+2*degreeProgram.length := by
  simp [beforeFactor,beforeSecond_length,factorBridge]
  omega

theorem scalarInputProgram_length : scalarInputProgram.length = 185 := by
  simp [scalarInputProgram,embedProgram,beforeFactor_length,degreeProgram_length,factorProgram_length]

theorem program_as_first : scalarInputProgram =
    embedProgram initialCode degreeProgram afterFirst secondStop := by
  simp only [scalarInputProgram,embedProgram,beforeFactor_length]
  simp [beforeFactor,beforeSecond,afterFirst,afterSecond,initialCode,List.append_assoc]

theorem program_as_second : scalarInputProgram =
    embedProgram beforeSecond degreeProgram afterSecond factorStop := by
  simp only [scalarInputProgram,embedProgram,beforeFactor_length,beforeSecond_length]
  simp [beforeFactor,afterSecond,List.append_assoc]

theorem initial_execute (s : MachineState) (hpc : s.pc = 0) :
    execute scalarInputProgram 3 s = some (initialState s) := by
  rw [program_as_first]
  simp [execute,step,embedProgram,initialCode,initialState,hpc]

theorem second_instruction (j : ℕ) (hj : j < secondBridge.length) :
    scalarInputProgram[3+degreeProgram.length+j]? = secondBridge[j]? := by
  rw [program_as_first]
  have h := NLAResultantScalarFactorMachine.getElem_middle
    (initialCode++degreeProgram.map (relocateInstruction 3 secondStop)) secondBridge
    (degreeProgram.map (relocateInstruction (7+degreeProgram.length) factorStop)++afterSecond) j hj
  simpa only [embedProgram,afterFirst,List.append_assoc,List.length_append,List.length_map,
    show initialCode.length = 3 by decide] using h

theorem factor_instruction (j : ℕ) (hj : j < factorBridge.length) :
    scalarInputProgram[7+2*degreeProgram.length+j]? = factorBridge[j]? := by
  rw [program_as_second]
  have h := NLAResultantScalarFactorMachine.getElem_middle
    (beforeSecond++degreeProgram.map (relocateInstruction (7+degreeProgram.length) factorStop)) factorBridge
    (factorProgram.map (relocateInstruction (9+2*degreeProgram.length) .halt)) j hj
  simpa only [embedProgram,afterSecond,List.append_assoc,List.length_append,List.length_map,
    beforeSecond_length,Nat.two_mul,Nat.add_assoc] using h

theorem second_execute (s : MachineState) (hZero : s.indices 1144 = 0)
    (hStop : scalarInputProgram[s.pc]? = some secondStop) :
    execute scalarInputProgram 5 s = some (secondState s) := by
  have h0 := second_instruction 0 (by decide)
  have h1 := second_instruction 1 (by decide)
  have h2 := second_instruction 2 (by decide)
  have h3 := second_instruction 3 (by decide)
  simp only [degreeProgram_length] at h0 h1 h2 h3
  simp [execute,step,hStop,secondStop,h0,h1,h2,h3,secondBridge,hZero,secondState,degreeProgram_length]

theorem factor_execute (s : MachineState) (hZero : s.indices 1144 = 0)
    (hStop : scalarInputProgram[s.pc]? = some factorStop) :
    execute scalarInputProgram 3 s = some (factorState s) := by
  have h0 := factor_instruction 0 (by decide)
  have h1 := factor_instruction 1 (by decide)
  simp only [degreeProgram_length] at h0 h1
  simp [execute,step,hStop,factorStop,h0,h1,factorBridge,hZero,factorState,degreeProgram_length]

theorem scalarInputProgram_correct (N M fbase gbase : ℕ) (f g : Polynomial ℂ)
    (hF : f ≠ 0) (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = 0)
    (hN : initial.indices 1140 = N) (hM : initial.indices 1141 = M)
    (hFBase : initial.indices 1142 = fbase) (hGBase : initial.indices 1143 = gbase)
    (hFWords : ∀ i < N, readComplex initial.memory fbase i = f.coeff i)
    (hGWords : ∀ i < M, readComplex initial.memory gbase i = g.coeff i) :
    ∃ steps final, execute scalarInputProgram steps initial = some final ∧ Halted scalarInputProgram final ∧
      final.pc = 184 ∧
      word final 28 29 = (-1:ℂ)^(f.natDegree*g.natDegree)*g.leadingCoeff^f.natDegree/f.leadingCoeff^g.natDegree ∧
      final.indices 1130 = f.natDegree ∧ final.indices 1131 = g.natDegree ∧
      word final 20 21 = f.leadingCoeff ∧ word final 22 23 = g.leadingCoeff ∧
      final.indices 16 = (if g = 0 then 0 else g.natDegree+1) ∧ final.memory = initial.memory ∧
      (∀ i, 6 ≤ i → i ≠ 15 → i ≠ 16 → i ≠ 1120 → i ≠ 1130 → i ≠ 1131 → i ≠ 1132 → i ≠ 1144 →
        final.indices i = initial.indices i) ∧
      (∀ i, 30 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ 12*(N+M)+22*(Nat.clog 2 (f.natDegree+1)+Nat.clog 2 (g.natDegree+1)+
        Nat.clog 2 (f.natDegree*g.natDegree+1))+98 := by
  have eSetup := initial_execute initial hpc
  obtain ⟨t1,s1,e1,stop1,pc1,out1,bound1,count1,cost1⟩ :=
    degreeProgram_in_caller initialCode afterFirst secondStop N fbase f (initialState initial)
      (by simp [initialState,initialCode]) (by simp [initialState,hN]) (by simp [initialState,hFBase])
      hf hFWords
  rw [←program_as_first] at e1 stop1
  have hZero1 : s1.indices 1144 = 0 := by
    simpa [initialState] using out1.indices 1144 (by decide) (by decide)
  have hM1 : s1.indices 1141 = M := by
    simpa [initialState,hM] using out1.indices 1141 (by decide) (by decide)
  have hGBase1 : s1.indices 1143 = gbase := by
    simpa [initialState,hGBase] using out1.indices 1143 (by decide) (by decide)
  have eSecond := second_execute s1 hZero1 stop1
  obtain ⟨t2,s2,e2,stop2,pc2,out2,bound2,count2,cost2⟩ :=
    degreeProgram_in_caller beforeSecond afterSecond factorStop M gbase g (secondState s1)
      (by simp [secondState,beforeSecond_length]) (by simp [secondState,hM1])
      (by simp [secondState,hGBase1]) hg (by simpa [secondState,out1.memory,initialState] using hGWords)
  rw [←program_as_second] at e2 stop2
  have hZero2 : s2.indices 1144 = 0 := by
    simpa [secondState,hZero1] using out2.indices 1144 (by decide) (by decide)
  have hDegreeF : s2.indices 1130 = f.natDegree := by
    simpa [secondState,out1.degree] using out2.indices 1130 (by decide) (by decide)
  have hAlpha2 : word s2 20 21 = f.leadingCoeff := by
    rw [word_frame (secondState s1) s2 (fun i hi => out2.registers i (by omega)) 20 21 (by decide) (by decide)]
    exact Complex.ext out1.leadRe out1.leadIm
  have hAlpha : word (factorState s2) 20 21 = f.leadingCoeff := by
    simpa [factorState,word] using hAlpha2
  have hBeta : word (factorState s2) 22 23 = g.leadingCoeff := Complex.ext out2.leadRe out2.leadIm
  have eFactorSetup := factor_execute s2 hZero2 stop2
  obtain ⟨t3,final,e3,stop3,pc3,value3,mem3,ix3,reg3,cost3⟩ :=
    factorProgram_in_caller beforeFactor [] .halt f.natDegree g.natDegree (factorState s2)
      (by simp [factorState,beforeFactor_length])
      (by simp [factorState,hDegreeF]) (by simp [factorState,out2.degree])
      (by rw [hAlpha]; exact leadingCoeff_ne_zero.mpr hF)
  change execute scalarInputProgram t3 (factorState s2) = some final at e3
  change Halted scalarInputProgram final at stop3
  have e01 := NLAScalarTrialSelector.execute_trans _ 3 t1 initial _ s1 eSetup e1
  have e02 := NLAScalarTrialSelector.execute_trans _ (3+t1) 5 initial s1 _ e01 eSecond
  have e03 := NLAScalarTrialSelector.execute_trans _ (3+t1+5) t2 initial _ s2 e02 e2
  have e04 := NLAScalarTrialSelector.execute_trans _ (3+t1+5+t2) 3 initial s2 _ e03 eFactorSetup
  have eAll := NLAScalarTrialSelector.execute_trans _ (3+t1+5+t2+3) t3 initial _ final e04 e3
  refine ⟨_,final,eAll,stop3,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by omega⟩
  · simpa [beforeFactor_length,degreeProgram_length] using pc3
  · simpa [hAlpha,hBeta] using value3
  · simpa [factorState,hDegreeF] using ix3 1130 (by decide) (by decide) (by decide)
  · simpa [factorState,out2.degree] using ix3 1131 (by decide) (by decide) (by decide)
  · have hFrame : ∀ i, 12 ≤ i → i ≠ 24 → i ≠ 25 → i ≠ 26 → i ≠ 27 → i ≠ 28 → i ≠ 29 →
        final.registers i = (factorState s2).registers i := reg3
    apply Complex.ext
    · simpa [word] using (hFrame 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (congrArg Complex.re hAlpha)
    · simpa [word] using (hFrame 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (congrArg Complex.im hAlpha)
  · apply Complex.ext
    · simpa [word] using (reg3 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (congrArg Complex.re hBeta)
    · simpa [word] using (reg3 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (congrArg Complex.im hBeta)
  · simpa [factorState,out2.count] using ix3 16 (by decide) (by decide) (by decide)
  · exact mem3.trans (out2.memory.trans out1.memory)
  · intro i hi hi15 hi16 hi1120 hi1130 hi1131 hi1132 hi1144
    rw [ix3 i (by omega) hi1120 hi1132]
    simp only [factorState,Function.update_of_ne hi1131]
    rw [out2.indices i hi hi16]
    simp only [secondState,Function.update_of_ne hi15,Function.update_of_ne (by omega : i ≠ 0),
      Function.update_of_ne hi1130]
    rw [out1.indices i hi hi16]
    simp [initialState,Function.update_of_ne hi15,Function.update_of_ne (by omega : i ≠ 0),
      Function.update_of_ne hi1144]
  · intro i hi
    rw [reg3 i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [factorState,Function.update_of_ne (by omega : i ≠ 23),Function.update_of_ne (by omega : i ≠ 22)]
    rw [out2.registers i (by omega)]
    simp only [secondState,Function.update_of_ne (by omega : i ≠ 21),Function.update_of_ne (by omega : i ≠ 20)]
    exact out1.registers i (by omega)

theorem scalarInputProgram_in_caller (before after : Program) (stop : Instruction)
    (N M fbase gbase : ℕ) (f g : Polynomial ℂ)
    (hF : f ≠ 0) (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hN : initial.indices 1140 = N) (hM : initial.indices 1141 = M)
    (hFBase : initial.indices 1142 = fbase) (hGBase : initial.indices 1143 = gbase)
    (hFWords : ∀ i < N, readComplex initial.memory fbase i = f.coeff i)
    (hGWords : ∀ i < M, readComplex initial.memory gbase i = g.coeff i) :
    ∃ steps final, execute (embedProgram before scalarInputProgram after stop) steps initial = some final ∧
      (embedProgram before scalarInputProgram after stop)[final.pc]? = some stop ∧ final.pc = before.length+184 ∧
      word final 28 29 = (-1:ℂ)^(f.natDegree*g.natDegree)*g.leadingCoeff^f.natDegree/f.leadingCoeff^g.natDegree ∧
      final.indices 1130 = f.natDegree ∧ final.indices 1131 = g.natDegree ∧
      word final 20 21 = f.leadingCoeff ∧ word final 22 23 = g.leadingCoeff ∧
      final.indices 16 = (if g = 0 then 0 else g.natDegree+1) ∧ final.memory = initial.memory ∧
      (∀ i, 6 ≤ i → i ≠ 15 → i ≠ 16 → i ≠ 1120 → i ≠ 1130 → i ≠ 1131 → i ≠ 1132 → i ≠ 1144 →
        final.indices i = initial.indices i) ∧
      (∀ i, 30 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ 12*(N+M)+22*(Nat.clog 2 (f.natDegree+1)+Nat.clog 2 (g.natDegree+1)+
        Nat.clog 2 (f.natDegree*g.natDegree+1))+98 := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hValue,hDegF,hDegG,hLeadF,hLeadG,hFlag,hMem,hIx,hReal,hCost⟩ :=
    scalarInputProgram_correct N M fbase gbase f g hF hf hg {initial with pc := 0} rfl hN hM
      hFBase hGBase hFWords hGWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before scalarInputProgram after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before scalarInputProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hValue,hDegF,hDegG,hLeadF,hLeadG,hFlag,hMem,hIx,hReal,hCost⟩

end NLAPolynomialResultantScalarInput

end
