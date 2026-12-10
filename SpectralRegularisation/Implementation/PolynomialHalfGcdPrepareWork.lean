module

public import SpectralRegularisation.Implementation.PolynomialHalfCutMachineWork
public import SpectralRegularisation.Implementation.PolynomialHighPartMachineWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdLeadingWork
public import SpectralRegularisation.Implementation.ResultantScalarFactorMachineWork

@[expose] public section

/-! Ordinary-word preparation of the first balanced half-GCD child.
The program computes the prescribed cut and materializes both high parts;
the recursive child's transform and scalar are not computed here. -/

noncomputable section
set_option maxRecDepth 16384
namespace NLAPolynomialHalfGcdPrepare

open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
open NLAPolynomialHalfGcdLift NLAPolynomialHalfGcdBounds NLAPolynomialHalfGcdLeading
open NLAPolynomialHalfCutMachine (halfCutProgram)
open NLAPolynomialHighPartMachine (highPartProgram)

def initialCode : Program := [.indexLiteral 1308 0 1]
def firstStop : Instruction := .indexAdd 1280 1300 1308 13
def firstBridge : Program := [.indexAdd 1281 1302 1308 14,.indexAdd 1282 1304 1308 15]
def cacheStop : Instruction := .indexAdd 1305 1284 1308 42
def secondBridge : Program := [
  .indexAdd 1280 1301 1308 43,.indexAdd 1281 1303 1308 44,.indexLiteral 1307 2 45,
  .indexMul 1306 1305 1307 46,.indexAdd 1306 1304 1306 47,.indexAdd 1282 1306 1308 48]

def beforeFirst : Program := embedProgram initialCode halfCutProgram firstBridge firstStop
def afterFirst : Program := secondBridge++highPartProgram.map (relocateInstruction 48 .halt)
def beforeSecond : Program := beforeFirst++highPartProgram.map (relocateInstruction 15 cacheStop)++secondBridge
def prepareProgram : Program := embedProgram beforeSecond highPartProgram [] .halt
def afterCut : Program := firstBridge++highPartProgram.map (relocateInstruction 15 cacheStop)++afterFirst

theorem beforeFirst_length : beforeFirst.length = 15 := by
  simp [beforeFirst,embedProgram,initialCode,firstBridge,NLAPolynomialHalfCutMachine.halfCutProgram_length]

theorem beforeSecond_length : beforeSecond.length = 48 := by
  simp [beforeSecond,beforeFirst_length,NLAPolynomialHighPartMachine.highPartProgram_length,secondBridge]

theorem prepareProgram_length : prepareProgram.length = 75 := by
  simp [prepareProgram,embedProgram,beforeSecond_length,NLAPolynomialHighPartMachine.highPartProgram_length]

theorem prepareProgram_as_first : prepareProgram = embedProgram beforeFirst highPartProgram afterFirst cacheStop := by
  simp [prepareProgram,beforeSecond,embedProgram,afterFirst,beforeFirst_length,
    NLAPolynomialHighPartMachine.highPartProgram_length,secondBridge,List.append_assoc]

theorem prepareProgram_as_cut : prepareProgram = embedProgram initialCode halfCutProgram afterCut firstStop := by
  rw [prepareProgram_as_first]
  simp [beforeFirst,embedProgram,initialCode,firstBridge,afterCut,afterFirst,
    NLAPolynomialHalfCutMachine.halfCutProgram_length,List.append_assoc]

def started (s : MachineState) : MachineState :=
  {s with pc := 1,indices := Function.update s.indices 1308 0}

def firstReady (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 1280 (s.indices 1300)
  let ix := Function.update ix 1281 (s.indices 1302)
  {s with pc := 15,indices := Function.update ix 1282 (s.indices 1304)}

def secondReady (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 1305 (s.indices 1284)
  let ix := Function.update ix 1280 (s.indices 1301)
  let ix := Function.update ix 1281 (s.indices 1303)
  let ix := Function.update ix 1307 2
  let ix := Function.update ix 1306 (s.indices 1284*2)
  let ix := Function.update ix 1306 (s.indices 1304+s.indices 1284*2)
  {s with pc := 48,indices := Function.update ix 1282 (s.indices 1304+s.indices 1284*2)}

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute prepareProgram 1 s = some (started s) := by
  rw [prepareProgram_as_cut]
  simp [execute,step,embedProgram,initialCode,hpc,started]

theorem firstBridge_instruction (i : ℕ) (hi : i < 2) : prepareProgram[13+i]? = firstBridge[i]? := by
  rw [prepareProgram_as_cut]
  have h := NLAResultantScalarFactorMachine.getElem_middle
    (initialCode++halfCutProgram.map (relocateInstruction 1 firstStop)) firstBridge
    (highPartProgram.map (relocateInstruction 15 cacheStop)++afterFirst) i (by simpa [firstBridge] using hi)
  simpa [embedProgram,initialCode,afterCut,NLAPolynomialHalfCutMachine.halfCutProgram_length,List.append_assoc] using h

theorem firstReady_execute (s : MachineState) (hFetch : prepareProgram[s.pc]? = some firstStop)
    (hZero : s.indices 1308 = 0) : execute prepareProgram 3 s = some (firstReady s) := by
  have h0 := firstBridge_instruction 0 (by decide)
  have h1 := firstBridge_instruction 1 (by decide)
  simp [execute,step,hFetch,firstStop,h0,h1,firstBridge,hZero,firstReady]

theorem secondBridge_instruction (i : ℕ) (hi : i < 6) : prepareProgram[42+i]? = secondBridge[i]? := by
  rw [prepareProgram_as_first]
  have h := NLAResultantScalarFactorMachine.getElem_middle
    (beforeFirst++highPartProgram.map (relocateInstruction 15 cacheStop)) secondBridge
    (highPartProgram.map (relocateInstruction 48 .halt)) i (by simpa [secondBridge] using hi)
  simpa [embedProgram,afterFirst,beforeFirst_length,NLAPolynomialHighPartMachine.highPartProgram_length,
    List.append_assoc] using h

theorem secondReady_execute (s : MachineState) (hFetch : prepareProgram[s.pc]? = some cacheStop)
    (hZero : s.indices 1308 = 0) : execute prepareProgram 7 s = some (secondReady s) := by
  have h0 := secondBridge_instruction 0 (by decide)
  have h1 := secondBridge_instruction 1 (by decide)
  have h2 := secondBridge_instruction 2 (by decide)
  have h3 := secondBridge_instruction 3 (by decide)
  have h4 := secondBridge_instruction 4 (by decide)
  have h5 := secondBridge_instruction 5 (by decide)
  simp [execute,step,hFetch,cacheStop,h0,h1,h2,h3,h4,h5,secondBridge,hZero,secondReady]

theorem prepareProgram_correct (N M fbase gbase W : ℕ) (f g : Polynomial ℂ)
    (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hFBefore : fbase+2*N ≤ W) (hGBefore : gbase+2*M ≤ W)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hN : initial.indices 1300 = N) (hM : initial.indices 1301 = M)
    (hFBase : initial.indices 1302 = fbase) (hGBase : initial.indices 1303 = gbase)
    (hW : initial.indices 1304 = W) (hDegree : initial.indices 1130 = f.natDegree)
    (hFWords : ∀ i < N, readComplex initial.memory fbase i = f.coeff i)
    (hGWords : ∀ i < M, readComplex initial.memory gbase i = g.coeff i) :
    let cut := (f.natDegree+1)/2
    ∃ ticks final, execute prepareProgram ticks initial = some final ∧ Halted prepareProgram final ∧
      final.pc = 74 ∧ final.indices 1283 = cut ∧ final.indices 1305 = N-cut ∧
      final.indices 1284 = M-cut ∧ final.indices 1306 = W+2*(N-cut) ∧
      (highPart cut f).degree < ((N-cut : ℕ) : WithBot ℕ) ∧
      (highPart cut g).degree < ((M-cut : ℕ) : WithBot ℕ) ∧
      (∀ i < N-cut, readComplex final.memory W i = (highPart cut f).coeff i) ∧
      (∀ i < M-cut, readComplex final.memory (W+2*(N-cut)) i = (highPart cut g).coeff i) ∧
      (∀ i < N, readComplex final.memory fbase i = f.coeff i) ∧
      (∀ i < M, readComplex final.memory gbase i = g.coeff i) ∧
      (∀ x, x < W ∨ W+2*(N-cut)+2*(M-cut) ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1309 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ 3*f.natDegree+11*((N-cut)+(M-cut))+55 := by
  let cut := (f.natDegree+1)/2
  obtain ⟨tc,s1,ec,sc,pc1,cut1,mem1,reg1,ix1,cost1⟩ :=
    NLAPolynomialHalfCutMachine.halfCutProgram_in_caller initialCode afterCut firstStop
      (started initial) (by simp [started,initialCode])
  rw [←prepareProgram_as_cut] at ec sc
  have saved1 (i : ℕ) (hi : 1300 ≤ i) : s1.indices i = (started initial).indices i :=
    ix1 i (by omega) (by omega) (by omega)
  have zero1 : s1.indices 1308 = 0 := by simpa [started] using saved1 1308 (by decide)
  have cut1' : s1.indices 1283 = cut := by simpa [started,hDegree,cut] using cut1
  obtain ⟨tf,s2,ef,sf,pc2,countF,zeroF,degreeF,wordsF,originalF,memF,ixF,regF,costF⟩ :=
    NLAPolynomialHighPartMachine.highPartProgram_in_caller beforeFirst afterFirst cacheStop
      N cut fbase W f hf hFBefore (firstReady s1)
      (by simp [firstReady,beforeFirst_length])
      (by simpa [firstReady,started,hN] using saved1 1300 (by decide))
      (by simpa [firstReady] using cut1')
      (by simpa [firstReady,started,hFBase] using saved1 1302 (by decide))
      (by simpa [firstReady,started,hW] using saved1 1304 (by decide))
      (by simpa [firstReady,mem1,started] using hFWords)
  rw [←prepareProgram_as_first] at ef sf
  have cut2 : s2.indices 1283 = cut := by simpa [firstReady] using
    (ixF 1283 (by decide) (by decide) (by decide) (by decide) (by decide)).trans cut1'
  have zero2 : s2.indices 1308 = 0 := by simpa [firstReady] using
    (ixF 1308 (by decide) (by decide) (by decide) (by decide) (by decide)).trans zero1
  have saved2 (i : ℕ) (hi : 1300 ≤ i) : s2.indices i = s1.indices i := by
    simpa [firstReady,Function.update_of_ne (by omega : i ≠ 1280),
      Function.update_of_ne (by omega : i ≠ 1281),Function.update_of_ne (by omega : i ≠ 1282)] using
      ixF i (by omega) (by omega) (by omega) (by omega) (by omega)
  have secondWords : ∀ i < M, readComplex (secondReady s2).memory gbase i = g.coeff i := by
    intro i hi
    have hr := memF (gbase+2*i) (Or.inl (by omega))
    have him := memF (gbase+2*i+1) (Or.inl (by omega))
    exact (NLAPolynomialPadCopy.readComplex_congr gbase i hr him).trans (by
      simpa [firstReady,mem1,started] using hGWords i hi)
  obtain ⟨tg,final,eg,sg,pcG,countG,zeroG,degreeG,wordsG,originalG,memG,ixG,regG,costG⟩ :=
    NLAPolynomialHighPartMachine.highPartProgram_in_caller beforeSecond [] .halt
      M cut gbase (W+2*(N-cut)) g hg (by omega) (secondReady s2)
      (by simp [secondReady,beforeSecond_length])
      (by simp [secondReady,saved2 1301 (by decide),saved1 1301 (by decide),started,hM])
      (by simpa [secondReady] using cut2)
      (by simp [secondReady,saved2 1303 (by decide),saved1 1303 (by decide),started,hGBase])
      (by simp [secondReady,countF,saved2 1304 (by decide),saved1 1304 (by decide),started,hW,Nat.mul_comm]) secondWords
  change execute prepareProgram tg (secondReady s2) = some final at eg
  change Halted prepareProgram final at sg
  have e0 := setup_execute initial hpc
  have e1 := firstReady_execute s1 sc zero1
  have e2 := secondReady_execute s2 sf zero2
  have run0 := NLAScalarTrialSelector.execute_trans _ 1 tc initial _ s1 e0 ec
  have run1 := NLAScalarTrialSelector.execute_trans _ (1+tc) 3 initial s1 _ run0 e1
  have run2 := NLAScalarTrialSelector.execute_trans _ (1+tc+3) tf initial _ s2 run1 ef
  have run3 := NLAScalarTrialSelector.execute_trans _ (1+tc+3+tf) 7 initial s2 _ run2 e2
  have run4 := NLAScalarTrialSelector.execute_trans _ (1+tc+3+tf+7) tg initial _ final run3 eg
  have wholeMem : ∀ x, x < W ∨ W+2*(N-cut)+2*(M-cut) ≤ x → final.memory x = initial.memory x := by
    intro x hx
    rw [memG x (by rcases hx with h|h <;> omega)]
    change s2.memory x = initial.memory x
    rw [memF x (by rcases hx with h|h <;> omega)]
    exact congrFun mem1 x
  refine ⟨1+tc+3+tf+7+tg,final,run4,sg,?_,?_,?_,countG,?_,degreeF,degreeG,?_,wordsG,?_,?_,wholeMem,?_,?_,?_⟩
  · simpa [beforeSecond_length] using pcG
  · simpa [secondReady] using (ixG 1283 (by decide) (by decide) (by decide) (by decide) (by decide)).trans cut2
  · simpa [secondReady,countF] using ixG 1305 (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa [secondReady,countF,saved2 1304 (by decide),saved1 1304 (by decide),started,hW,Nat.mul_comm,cut] using
      ixG 1306 (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro i hi
    have hr := memG (W+2*i) (Or.inl (by omega))
    have him := memG (W+2*i+1) (Or.inl (by omega))
    exact (NLAPolynomialPadCopy.readComplex_congr W i hr him).trans (wordsF i hi)
  · intro i hi
    have hr := wholeMem (fbase+2*i) (Or.inl (by omega))
    have him := wholeMem (fbase+2*i+1) (Or.inl (by omega))
    exact (NLAPolynomialPadCopy.readComplex_congr fbase i hr him).trans (hFWords i hi)
  · intro i hi
    have hr := wholeMem (gbase+2*i) (Or.inl (by omega))
    have him := wholeMem (gbase+2*i+1) (Or.inl (by omega))
    exact (NLAPolynomialPadCopy.readComplex_congr gbase i hr him).trans (hGWords i hi)
  · intro i hi
    rw [ixG i (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [secondReady,Function.update_of_ne (by omega : i ≠ 1282),Function.update_of_ne (by omega : i ≠ 1306),
      Function.update_of_ne (by omega : i ≠ 1307),Function.update_of_ne (by omega : i ≠ 1281),
      Function.update_of_ne (by omega : i ≠ 1280),Function.update_of_ne (by omega : i ≠ 1305)]
    rw [saved2 i (by omega),saved1 i (by omega)]
    simp [started,Function.update_of_ne (by omega : i ≠ 1308)]
  · intro i hi
    exact (regG i hi).trans ((regF i hi).trans (congrFun reg1 i))
  · have hc : tc ≤ 3*f.natDegree+12 := by simpa [started,hDegree] using cost1
    omega

theorem prepareProgram_in_caller (before after : Program) (stop : Instruction)
    (N M fbase gbase W : ℕ) (f g : Polynomial ℂ)
    (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hFBefore : fbase+2*N ≤ W) (hGBefore : gbase+2*M ≤ W)
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hN : initial.indices 1300 = N) (hM : initial.indices 1301 = M)
    (hFBase : initial.indices 1302 = fbase) (hGBase : initial.indices 1303 = gbase)
    (hW : initial.indices 1304 = W) (hDegree : initial.indices 1130 = f.natDegree)
    (hFWords : ∀ i < N, readComplex initial.memory fbase i = f.coeff i)
    (hGWords : ∀ i < M, readComplex initial.memory gbase i = g.coeff i) :
    let cut := (f.natDegree+1)/2
    ∃ ticks final, execute (embedProgram before prepareProgram after stop) ticks initial = some final ∧
      (embedProgram before prepareProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+74 ∧ final.indices 1283 = cut ∧ final.indices 1305 = N-cut ∧
      final.indices 1284 = M-cut ∧ final.indices 1306 = W+2*(N-cut) ∧
      (highPart cut f).degree < ((N-cut : ℕ) : WithBot ℕ) ∧
      (highPart cut g).degree < ((M-cut : ℕ) : WithBot ℕ) ∧
      (∀ i < N-cut, readComplex final.memory W i = (highPart cut f).coeff i) ∧
      (∀ i < M-cut, readComplex final.memory (W+2*(N-cut)) i = (highPart cut g).coeff i) ∧
      (∀ i < N, readComplex final.memory fbase i = f.coeff i) ∧
      (∀ i < M, readComplex final.memory gbase i = g.coeff i) ∧
      (∀ x, x < W ∨ W+2*(N-cut)+2*(M-cut) ≤ x → final.memory x = initial.memory x) ∧
      (∀ i, 1309 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ 3*f.natDegree+11*((N-cut)+(M-cut))+55 := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hCut,hFCount,hGCount,hGPointer,hFBound,hGBound,hFOut,hGOut,
      hOriginalF,hOriginalG,hMem,hIx,hReal,hCost⟩ :=
    prepareProgram_correct N M fbase gbase W f g hf hg hFBefore hGBefore
      {initial with pc := 0} rfl hN hM hFBase hGBase hW hDegree hFWords hGWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before prepareProgram after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before prepareProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hCut,hFCount,hGCount,hGPointer,hFBound,hGBound,hFOut,hGOut,
    hOriginalF,hOriginalG,hMem,hIx,hReal,hCost⟩

theorem first_child_properties (f g : Polynomial ℂ) (hf : f ≠ 0) (hPos : 0 < f.natDegree)
    (hOrder : g.natDegree ≤ f.natDegree) :
    let cut := (f.natDegree+1)/2
    highPart cut f ≠ 0 ∧ (highPart cut g).natDegree ≤ (highPart cut f).natDegree ∧
      (highPart cut f).natDegree < f.natDegree := by
  dsimp
  have hCut : 0 < (f.natDegree+1)/2 ∧ (f.natDegree+1)/2 ≤ f.natDegree := by omega
  refine ⟨highPart_ne_zero _ f hf hCut.2,?_,?_⟩
  · simp only [highPart_natDegree]
    omega
  · rw [highPart_natDegree]
    omega

end NLAPolynomialHalfGcdPrepare
end
