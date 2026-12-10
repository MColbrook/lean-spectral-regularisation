module

public import SpectralRegularisation.Implementation.PolynomialResultantScalarInputWork

@[expose] public section

/-! The ordinary two-polynomial scan prefix on its full zero/constant domain.
An arbitrary continuation is not executed by the prefix theorem. -/

noncomputable section
set_option maxRecDepth 16384

namespace NLAPolynomialResultantInputScan

open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAPolynomialResultantScalarInput Polynomial
open NLAResultantScalarFactorMachine (word word_frame)

def prefixProgram (tail : Program) : Program := beforeFactor++tail
def afterSecond (tail : Program) : Program := factorBridge++tail
def afterFirst (tail : Program) : Program := secondBridge ++
  degreeProgram.map (relocateInstruction (7+degreeProgram.length) factorStop) ++ afterSecond tail

theorem prefixProgram_length (tail : Program) : (prefixProgram tail).length = 57+tail.length := by
  simp [prefixProgram,beforeFactor_length,degreeProgram_length]

theorem prefixProgram_correct (tail : Program) (N M fbase gbase : ℕ) (f g : Polynomial ℂ)
    (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = 0)
    (hN : initial.indices 1140 = N) (hM : initial.indices 1141 = M)
    (hFBase : initial.indices 1142 = fbase) (hGBase : initial.indices 1143 = gbase)
    (hFWords : ∀ i < N, readComplex initial.memory fbase i = f.coeff i)
    (hGWords : ∀ i < M, readComplex initial.memory gbase i = g.coeff i) :
    ∃ steps final, execute (prefixProgram tail) steps initial = some final ∧ final.pc = 57 ∧
      final.indices 1130 = f.natDegree ∧ final.indices 1131 = g.natDegree ∧
      word final 20 21 = f.leadingCoeff ∧ word final 22 23 = g.leadingCoeff ∧
      final.indices 1144 = 0 ∧ final.indices 16 = (if g = 0 then 0 else g.natDegree+1) ∧
      final.memory = initial.memory ∧
      (∀ i, 6 ≤ i → i ≠ 15 → i ≠ 16 → i ≠ 1130 → i ≠ 1131 → i ≠ 1144 →
        final.indices i = initial.indices i) ∧
      (∀ i, 24 ≤ i → final.registers i = initial.registers i) ∧ steps ≤ 12*(N+M)+31 := by
  have hAsFirst : prefixProgram tail = embedProgram initialCode degreeProgram (afterFirst tail) secondStop := by
    simp [prefixProgram,embedProgram,beforeFactor,beforeSecond,afterFirst,afterSecond,initialCode,List.append_assoc]
  have hAsSecond : prefixProgram tail = embedProgram beforeSecond degreeProgram (afterSecond tail) factorStop := by
    simp only [prefixProgram,embedProgram,beforeSecond_length]
    simp [beforeFactor,afterSecond,List.append_assoc]
  have eSetup : execute (prefixProgram tail) 3 initial = some (initialState initial) := by
    rw [hAsFirst]
    simp [execute,step,embedProgram,initialCode,initialState,hpc]
  obtain ⟨t1,s1,e1,stop1,pc1,out1,bound1,count1,cost1⟩ :=
    degreeProgram_in_caller initialCode (afterFirst tail) secondStop N fbase f (initialState initial)
      (by simp [initialState,initialCode]) (by simp [initialState,hN]) (by simp [initialState,hFBase]) hf hFWords
  rw [←hAsFirst] at e1 stop1
  have hZero1 : s1.indices 1144 = 0 := by
    simpa [initialState] using out1.indices 1144 (by decide) (by decide)
  have hM1 : s1.indices 1141 = M := by
    simpa [initialState,hM] using out1.indices 1141 (by decide) (by decide)
  have hGBase1 : s1.indices 1143 = gbase := by
    simpa [initialState,hGBase] using out1.indices 1143 (by decide) (by decide)
  have hSecondInstruction (j : ℕ) (hj : j < secondBridge.length) :
      (prefixProgram tail)[3+degreeProgram.length+j]? = secondBridge[j]? := by
    rw [hAsFirst]
    have h := NLAResultantScalarFactorMachine.getElem_middle
      (initialCode++degreeProgram.map (relocateInstruction 3 secondStop)) secondBridge
      (degreeProgram.map (relocateInstruction (7+degreeProgram.length) factorStop)++afterSecond tail) j hj
    simpa only [embedProgram,afterFirst,List.append_assoc,List.length_append,List.length_map,
      show initialCode.length = 3 by decide] using h
  have eSecond : execute (prefixProgram tail) 5 s1 = some (secondState s1) := by
    have h0 := hSecondInstruction 0 (by decide)
    have h1 := hSecondInstruction 1 (by decide)
    have h2 := hSecondInstruction 2 (by decide)
    have h3 := hSecondInstruction 3 (by decide)
    simp only [degreeProgram_length] at h0 h1 h2 h3
    simp [execute,step,stop1,secondStop,h0,h1,h2,h3,secondBridge,hZero1,secondState,degreeProgram_length]
  obtain ⟨t2,s2,e2,stop2,pc2,out2,bound2,count2,cost2⟩ :=
    degreeProgram_in_caller beforeSecond (afterSecond tail) factorStop M gbase g (secondState s1)
      (by simp [secondState,beforeSecond_length]) (by simp [secondState,hM1])
      (by simp [secondState,hGBase1]) hg (by simpa [secondState,out1.memory,initialState] using hGWords)
  rw [←hAsSecond] at e2 stop2
  have hZero2 : s2.indices 1144 = 0 := by
    simpa [secondState,hZero1] using out2.indices 1144 (by decide) (by decide)
  have hDegreeF : s2.indices 1130 = f.natDegree := by
    simpa [secondState,out1.degree] using out2.indices 1130 (by decide) (by decide)
  have hAlpha2 : word s2 20 21 = f.leadingCoeff := by
    rw [word_frame (secondState s1) s2 (fun i hi => out2.registers i (by omega)) 20 21 (by decide) (by decide)]
    exact Complex.ext out1.leadRe out1.leadIm
  have hFactorInstruction (j : ℕ) (hj : j < factorBridge.length) :
      (prefixProgram tail)[7+2*degreeProgram.length+j]? = factorBridge[j]? := by
    rw [hAsSecond]
    have h := NLAResultantScalarFactorMachine.getElem_middle
      (beforeSecond++degreeProgram.map (relocateInstruction (7+degreeProgram.length) factorStop)) factorBridge tail j hj
    simpa only [embedProgram,afterSecond,List.append_assoc,List.length_append,List.length_map,
      beforeSecond_length,Nat.two_mul,Nat.add_assoc] using h
  have eFactorSetup : execute (prefixProgram tail) 3 s2 = some (factorState s2) := by
    have h0 := hFactorInstruction 0 (by decide)
    have h1 := hFactorInstruction 1 (by decide)
    simp only [degreeProgram_length] at h0 h1
    simp [execute,step,stop2,factorStop,h0,h1,factorBridge,hZero2,factorState,degreeProgram_length]
  have e01 := NLAScalarTrialSelector.execute_trans _ 3 t1 initial _ s1 eSetup e1
  have e02 := NLAScalarTrialSelector.execute_trans _ (3+t1) 5 initial s1 _ e01 eSecond
  have e03 := NLAScalarTrialSelector.execute_trans _ (3+t1+5) t2 initial _ s2 e02 e2
  have eAll := NLAScalarTrialSelector.execute_trans _ (3+t1+5+t2) 3 initial s2 _ e03 eFactorSetup
  refine ⟨_,factorState s2,eAll,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by omega⟩
  · simp [factorState,degreeProgram_length]
  · simp [factorState,hDegreeF]
  · simp [factorState,out2.degree]
  · simpa [factorState,word] using hAlpha2
  · exact Complex.ext out2.leadRe out2.leadIm
  · simpa [factorState] using hZero2
  · simpa [factorState] using out2.count
  · exact out2.memory.trans out1.memory
  · intro i hi hi15 hi16 hi1130 hi1131 hi1144
    simp only [factorState,Function.update_of_ne hi1131]
    rw [out2.indices i hi hi16]
    simp only [secondState,Function.update_of_ne hi15,Function.update_of_ne (by omega : i ≠ 0),
      Function.update_of_ne hi1130]
    rw [out1.indices i hi hi16]
    simp [initialState,Function.update_of_ne hi15,Function.update_of_ne (by omega : i ≠ 0),
      Function.update_of_ne hi1144]
  · intro i hi
    simp only [factorState,Function.update_of_ne (by omega : i ≠ 23),Function.update_of_ne (by omega : i ≠ 22)]
    rw [out2.registers i (by omega)]
    simp only [secondState,Function.update_of_ne (by omega : i ≠ 21),Function.update_of_ne (by omega : i ≠ 20)]
    exact out1.registers i (by omega)

theorem scanProgram_correct (N M fbase gbase : ℕ) (f g : Polynomial ℂ)
    (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = 0)
    (hN : initial.indices 1140 = N) (hM : initial.indices 1141 = M)
    (hFBase : initial.indices 1142 = fbase) (hGBase : initial.indices 1143 = gbase)
    (hFWords : ∀ i < N, readComplex initial.memory fbase i = f.coeff i)
    (hGWords : ∀ i < M, readComplex initial.memory gbase i = g.coeff i) :
    ∃ steps final, execute (prefixProgram [.halt]) steps initial = some final ∧ Halted (prefixProgram [.halt]) final ∧
      final.pc = 57 ∧ final.indices 1130 = f.natDegree ∧ final.indices 1131 = g.natDegree ∧
      word final 20 21 = f.leadingCoeff ∧ word final 22 23 = g.leadingCoeff ∧
      final.indices 1144 = 0 ∧ final.indices 16 = (if g = 0 then 0 else g.natDegree+1) ∧
      final.memory = initial.memory ∧
      (∀ i, 6 ≤ i → i ≠ 15 → i ≠ 16 → i ≠ 1130 → i ≠ 1131 → i ≠ 1144 →
        final.indices i = initial.indices i) ∧
      (∀ i, 24 ≤ i → final.registers i = initial.registers i) ∧ steps ≤ 12*(N+M)+31 := by
  obtain ⟨ticks,final,hRun,hPc,hF,hG,hLeadF,hLeadG,hZero,hFlag,hMem,hIx,hReal,hCost⟩ :=
    prefixProgram_correct [.halt] N M fbase gbase f g hf hg initial hpc hN hM hFBase hGBase hFWords hGWords
  refine ⟨ticks,final,hRun,?_,hPc,hF,hG,hLeadF,hLeadG,hZero,hFlag,hMem,hIx,hReal,hCost⟩
  change (beforeFactor++[.halt])[final.pc]? = some .halt
  rw [hPc,show (57:ℕ) = beforeFactor.length by simp [beforeFactor_length,degreeProgram_length]]
  exact instruction_at_prefix beforeFactor [] .halt

theorem scanProgram_in_caller (before after : Program) (stop : Instruction)
    (N M fbase gbase : ℕ) (f g : Polynomial ℂ)
    (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hN : initial.indices 1140 = N) (hM : initial.indices 1141 = M)
    (hFBase : initial.indices 1142 = fbase) (hGBase : initial.indices 1143 = gbase)
    (hFWords : ∀ i < N, readComplex initial.memory fbase i = f.coeff i)
    (hGWords : ∀ i < M, readComplex initial.memory gbase i = g.coeff i) :
    ∃ steps final,
      execute (embedProgram before (prefixProgram [.halt]) after stop) steps initial = some final ∧
      (embedProgram before (prefixProgram [.halt]) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+57 ∧ final.indices 1130 = f.natDegree ∧ final.indices 1131 = g.natDegree ∧
      word final 20 21 = f.leadingCoeff ∧ word final 22 23 = g.leadingCoeff ∧
      final.indices 1144 = 0 ∧ final.indices 16 = (if g = 0 then 0 else g.natDegree+1) ∧
      final.memory = initial.memory ∧
      (∀ i, 6 ≤ i → i ≠ 15 → i ≠ 16 → i ≠ 1130 → i ≠ 1131 → i ≠ 1144 →
        final.indices i = initial.indices i) ∧
      (∀ i, 24 ≤ i → final.registers i = initial.registers i) ∧ steps ≤ 12*(N+M)+31 := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hF,hG,hLeadF,hLeadG,hZero,hFlag,hMem,hIx,hReal,hCost⟩ :=
    scanProgram_correct N M fbase gbase f g hf hg {initial with pc := 0} rfl hN hM hFBase hGBase hFWords hGWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before (prefixProgram [.halt]) after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before (prefixProgram [.halt]) after stop final hHalt,
    congrArg (before.length+·) hPc,hF,hG,hLeadF,hLeadG,hZero,hFlag,hMem,hIx,hReal,hCost⟩

end NLAPolynomialResultantInputScan

end
