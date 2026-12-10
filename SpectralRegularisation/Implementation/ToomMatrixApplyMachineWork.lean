module

public import SpectralRegularisation.Implementation.ToomPolynomialRowMachineWork

@[expose] public section

/-! Two ordinary polynomial rows, executed by the same concrete Toom-backed
program.  This is matrix application, not a recursive half-GCD controller. -/

noncomputable section
set_option maxRecDepth 16384

namespace NLAToomMatrixApplyMachine

open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
  NLAPolynomialRowProductMachine NLAToomPolynomialRowMachine

def initialCode : Program := [
  .indexLiteral 1159 0 1,
  .indexAdd 1100 1150 1159 2,.indexAdd 1101 1151 1159 3,
  .indexAdd 1102 1152 1159 4,.indexAdd 1103 1155 1159 5,
  .indexAdd 1104 1156 1159 6,.indexAdd 1105 1157 1159 7]

def firstStop (k : ℕ) : Instruction :=
  .indexAdd 1101 1153 1159 (7+(concreteRowProgram k).length)

def secondBridge (k : ℕ) : Program := [
  .indexAdd 1102 1154 1159 (8+(concreteRowProgram k).length),
  .indexAdd 1105 1106 1106 (9+(concreteRowProgram k).length),
  .indexAdd 1105 1105 1157 (10+(concreteRowProgram k).length)]

def beforeSecond (k : ℕ) : Program := initialCode ++
  (concreteRowProgram k).map (relocateInstruction 7 (firstStop k)) ++ secondBridge k

def matrixProgram (k : ℕ) : Program :=
  embedProgram (beforeSecond k) (concreteRowProgram k) [] .halt

def afterFirst (k : ℕ) : Program := secondBridge k ++
  (concreteRowProgram k).map (relocateInstruction (10+(concreteRowProgram k).length) .halt)

def initialState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 1159 0
  let ix := Function.update ix 1100 (s.indices 1150)
  let ix := Function.update ix 1101 (s.indices 1151)
  let ix := Function.update ix 1102 (s.indices 1152)
  let ix := Function.update ix 1103 (s.indices 1155)
  let ix := Function.update ix 1104 (s.indices 1156)
  {s with pc := 7,indices := Function.update ix 1105 (s.indices 1157)}

def secondState (k : ℕ) (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 1101 (s.indices 1153)
  let ix := Function.update ix 1102 (s.indices 1154)
  {s with
    pc := 10+(concreteRowProgram k).length
    indices := Function.update ix 1105 (s.indices 1106+s.indices 1106+s.indices 1157)}

theorem initialCode_length : initialCode.length = 7 := by decide

theorem beforeSecond_length (k : ℕ) :
    (beforeSecond k).length = 10+(concreteRowProgram k).length := by
  simp [beforeSecond,initialCode_length,secondBridge]
  omega

theorem matrixProgram_length (k : ℕ) :
    (matrixProgram k).length = 10+2*(concreteRowProgram k).length := by
  simp [matrixProgram,embedProgram,beforeSecond_length]
  omega

theorem program_as_first (k : ℕ) : matrixProgram k =
    embedProgram initialCode (concreteRowProgram k) (afterFirst k) (firstStop k) := by
  simp only [matrixProgram,embedProgram,beforeSecond_length,initialCode_length]
  simp [beforeSecond,afterFirst,List.append_assoc]

theorem initial_execute (k : ℕ) (s : MachineState) (hpc : s.pc = 0) :
    execute (matrixProgram k) 7 s = some (initialState s) := by
  rw [program_as_first]
  simp [execute,step,embedProgram,initialCode,initialState,hpc]

theorem bridge_execute (k : ℕ) (s : MachineState)
    (hZero : s.indices 1159 = 0)
    (hStop : (matrixProgram k)[s.pc]? = some (firstStop k)) :
    execute (matrixProgram k) 4 s = some (secondState k s) := by
  have h1 : (matrixProgram k)[7+(concreteRowProgram k).length]? =
      some (.indexAdd 1102 1154 1159 (8+(concreteRowProgram k).length)) := by
    rw [program_as_first]
    simp [embedProgram,initialCode_length,afterFirst,secondBridge,List.append_assoc]
  have h2 : (matrixProgram k)[8+(concreteRowProgram k).length]? =
      some (.indexAdd 1105 1106 1106 (9+(concreteRowProgram k).length)) := by
    rw [program_as_first]
    simp [embedProgram,initialCode_length,afterFirst,secondBridge,List.append_assoc,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have h3 : (matrixProgram k)[9+(concreteRowProgram k).length]? =
      some (.indexAdd 1105 1105 1157 (10+(concreteRowProgram k).length)) := by
    rw [program_as_first]
    simp [embedProgram,initialCode_length,afterFirst,secondBridge,List.append_assoc,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  simp [execute,step,hStop,firstStop,h1,h2,h3,hZero,secondState]

theorem readComplex_eq_of_below (memory other : ℕ → ℝ) (limit base i : ℕ)
    (hMemory : ∀ address < limit, memory address = other address)
    (hIndex : base+2*i+1 < limit) :
    readComplex memory base i = readComplex other base i := by
  unfold readComplex
  rw [hMemory _ (by omega),hMemory _ hIndex]

theorem matrixProgram_correct (k : ℕ) (hk : 2 ≤ k)
    (P asrc bsrc csrc dsrc fsrc gsrc out : ℕ) (hP : 0 < P)
    (hA : asrc+2*P ≤ out) (hB : bsrc+2*P ≤ out)
    (hC : csrc+2*P ≤ out) (hD : dsrc+2*P ≤ out)
    (hF : fsrc+2*P ≤ out) (hG : gsrc+2*P ≤ out)
    (a b c d f g : Polynomial ℂ)
    (ha : a.degree < (P : WithBot ℕ)) (hb : b.degree < (P : WithBot ℕ))
    (hc : c.degree < (P : WithBot ℕ)) (hd : d.degree < (P : WithBot ℕ))
    (hf : f.degree < (P : WithBot ℕ)) (hg : g.degree < (P : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = 0)
    (hCount : initial.indices 1150 = P) (hASrc : initial.indices 1151 = asrc)
    (hBSrc : initial.indices 1152 = bsrc) (hCSrc : initial.indices 1153 = csrc)
    (hDSrc : initial.indices 1154 = dsrc) (hFSrc : initial.indices 1155 = fsrc)
    (hGSrc : initial.indices 1156 = gsrc) (hOut : initial.indices 1157 = out)
    (hAWords : ∀ i < P, readComplex initial.memory asrc i = a.coeff i)
    (hBWords : ∀ i < P, readComplex initial.memory bsrc i = b.coeff i)
    (hCWords : ∀ i < P, readComplex initial.memory csrc i = c.coeff i)
    (hDWords : ∀ i < P, readComplex initial.memory dsrc i = d.coeff i)
    (hFWords : ∀ i < P, readComplex initial.memory fsrc i = f.coeff i)
    (hGWords : ∀ i < P, readComplex initial.memory gsrc i = g.coeff i) :
    let stride := (4+67*k)*P
    ∃ steps final, execute (matrixProgram k) steps initial = some final ∧
      Halted (matrixProgram k) final ∧ final.pc = 9+2*(concreteRowProgram k).length ∧
      final.indices 1106 = stride ∧ final.indices 1105 = out+2*stride ∧
      (∀ i < 2*P-1, readComplex final.memory out i = (a*f+b*g).coeff i) ∧
      (∀ i < 2*P-1, readComplex final.memory (out+2*stride) i = (c*f+d*g).coeff i) ∧
      (∀ address, address < out ∨ out+4*stride ≤ address → final.memory address = initial.memory address) ∧
      (∀ i, 1024 ≤ i → i ≠ 1100 → i ≠ 1101 → i ≠ 1102 → i ≠ 1103 → i ≠ 1104 →
        i ≠ 1105 → i ≠ 1106 → i ≠ 1110 → i ≠ 1111 → i ≠ 1112 → i ≠ 1113 → i ≠ 1159 →
        final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ 4*NLAToomRootExecution.rootClock k P+44*(2*P-1)+79 := by
  let stride := (4+67*k)*P
  have hStride : 4*P ≤ stride := by dsimp [stride]; rw [Nat.add_mul]; omega
  have hSetup := initial_execute k initial hpc
  obtain ⟨t1,s1,e1,stop1,pc1,stride1,words1,mem1,ix1,real1,cost1⟩ :=
    concreteRowProgram_in_caller initialCode (afterFirst k) (firstStop k) k hk
      P asrc bsrc fsrc gsrc out hP hA hB hF hG a b f g ha hb hf hg (initialState initial)
      (by simp [initialState,initialCode_length])
      (by simp [initialState,hCount]) (by simp [initialState,hASrc])
      (by simp [initialState,hBSrc]) (by simp [initialState,hFSrc])
      (by simp [initialState,hGSrc]) (by simp [initialState,hOut])
      hAWords hBWords hFWords hGWords
  rw [←program_as_first] at e1 stop1
  have hSaved (i : ℕ) (hi : 1150 ≤ i) (hne : i ≠ 1159) : s1.indices i = initial.indices i := by
    rw [ix1 i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp [initialState,Function.update_of_ne hne,Function.update_of_ne (by omega : i ≠ 1100),
      Function.update_of_ne (by omega : i ≠ 1101),Function.update_of_ne (by omega : i ≠ 1102),
      Function.update_of_ne (by omega : i ≠ 1103),Function.update_of_ne (by omega : i ≠ 1104),
      Function.update_of_ne (by omega : i ≠ 1105)]
  have hZero : s1.indices 1159 = 0 := by
    simpa [initialState] using ix1 1159 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hCount1 : s1.indices 1100 = P := by
    simpa [initialState,hCount] using ix1 1100 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hFSrc1 : s1.indices 1103 = fsrc := by
    simpa [initialState,hFSrc] using ix1 1103 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hGSrc1 : s1.indices 1104 = gsrc := by
    simpa [initialState,hGSrc] using ix1 1104 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have eBridge := bridge_execute k s1 hZero stop1
  have hRead1 (base i : ℕ) (hBase : base+2*P ≤ out) (hi : i < P) :
      readComplex s1.memory base i = readComplex initial.memory base i := by
    apply readComplex_eq_of_below _ _ out base i
    · intro address hAddress
      exact mem1 address (Or.inl hAddress)
    · omega
  obtain ⟨t2,final,e2,stop2,pc2,stride2,words2,mem2,ix2,real2,cost2⟩ :=
    concreteRowProgram_in_caller (beforeSecond k) [] .halt k hk
      P csrc dsrc fsrc gsrc (out+2*stride) hP (by omega) (by omega) (by omega) (by omega)
      c d f g hc hd hf hg (secondState k s1)
      (by simp [secondState,beforeSecond_length])
      (by simpa [secondState] using hCount1)
      (by simp [secondState,hSaved 1153 (by decide) (by decide),hCSrc])
      (by simp [secondState,hSaved 1154 (by decide) (by decide),hDSrc])
      (by simpa [secondState] using hFSrc1) (by simpa [secondState] using hGSrc1)
      (by simp [secondState,stride1,hSaved 1157 (by decide) (by decide),hOut,stride,Nat.two_mul,
        Nat.add_assoc,Nat.add_comm,Nat.add_left_comm])
      (fun i hi => (hRead1 csrc i hC hi).trans (hCWords i hi))
      (fun i hi => (hRead1 dsrc i hD hi).trans (hDWords i hi))
      (fun i hi => (hRead1 fsrc i hF hi).trans (hFWords i hi))
      (fun i hi => (hRead1 gsrc i hG hi).trans (hGWords i hi))
  change execute (matrixProgram k) t2 (secondState k s1) = some final at e2
  change Halted (matrixProgram k) final at stop2
  have eStart := NLAScalarTrialSelector.execute_trans _ 7 t1 initial _ s1 hSetup e1
  have eMiddle := NLAScalarTrialSelector.execute_trans _ (7+t1) 4 initial s1 _ eStart eBridge
  have eAll := NLAScalarTrialSelector.execute_trans _ (7+t1+4) t2 initial _ final eMiddle e2
  refine ⟨7+t1+4+t2,final,eAll,stop2,?_,stride2,?_,?_,words2,?_,?_,?_,by omega⟩
  · simp only [beforeSecond_length,concreteRowProgram_length] at pc2 ⊢
    omega
  · have h := ix2 1105 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simpa [secondState,stride1,hSaved 1157 (by decide) (by decide),hOut,stride,Nat.two_mul,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
  · intro i hi
    rw [readComplex_eq_of_below final.memory s1.memory (out+2*stride) out i
      (fun address hAddress => mem2 address (Or.inl hAddress)) (by omega)]
    exact words1 i hi
  · intro address hAddress
    rw [mem2 address (by omega)]
    exact mem1 address (by omega)
  · intro i hi hi1100 hi1101 hi1102 hi1103 hi1104 hi1105 hi1106 hi1110 hi1111 hi1112 hi1113 hi1159
    rw [ix2 i hi hi1106 hi1110 hi1111 hi1112 hi1113]
    simp only [secondState,Function.update_of_ne hi1105,Function.update_of_ne hi1102,Function.update_of_ne hi1101]
    rw [ix1 i hi hi1106 hi1110 hi1111 hi1112 hi1113]
    simp [initialState,Function.update_of_ne hi1100,Function.update_of_ne hi1101,Function.update_of_ne hi1102,
      Function.update_of_ne hi1103,Function.update_of_ne hi1104,Function.update_of_ne hi1105,Function.update_of_ne hi1159]
  · intro i hi
    exact (real2 i hi).trans (real1 i hi)

theorem matrixProgram_in_caller (before after : Program) (stop : Instruction)
    (k : ℕ) (hk : 2 ≤ k)
    (P asrc bsrc csrc dsrc fsrc gsrc out : ℕ) (hP : 0 < P)
    (hA : asrc+2*P ≤ out) (hB : bsrc+2*P ≤ out)
    (hC : csrc+2*P ≤ out) (hD : dsrc+2*P ≤ out)
    (hF : fsrc+2*P ≤ out) (hG : gsrc+2*P ≤ out)
    (a b c d f g : Polynomial ℂ)
    (ha : a.degree < (P : WithBot ℕ)) (hb : b.degree < (P : WithBot ℕ))
    (hc : c.degree < (P : WithBot ℕ)) (hd : d.degree < (P : WithBot ℕ))
    (hf : f.degree < (P : WithBot ℕ)) (hg : g.degree < (P : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hCount : initial.indices 1150 = P) (hASrc : initial.indices 1151 = asrc)
    (hBSrc : initial.indices 1152 = bsrc) (hCSrc : initial.indices 1153 = csrc)
    (hDSrc : initial.indices 1154 = dsrc) (hFSrc : initial.indices 1155 = fsrc)
    (hGSrc : initial.indices 1156 = gsrc) (hOut : initial.indices 1157 = out)
    (hAWords : ∀ i < P, readComplex initial.memory asrc i = a.coeff i)
    (hBWords : ∀ i < P, readComplex initial.memory bsrc i = b.coeff i)
    (hCWords : ∀ i < P, readComplex initial.memory csrc i = c.coeff i)
    (hDWords : ∀ i < P, readComplex initial.memory dsrc i = d.coeff i)
    (hFWords : ∀ i < P, readComplex initial.memory fsrc i = f.coeff i)
    (hGWords : ∀ i < P, readComplex initial.memory gsrc i = g.coeff i) :
    let stride := (4+67*k)*P
    ∃ steps final, execute (embedProgram before (matrixProgram k) after stop) steps initial = some final ∧
      (embedProgram before (matrixProgram k) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+(9+2*(concreteRowProgram k).length) ∧
      final.indices 1106 = stride ∧ final.indices 1105 = out+2*stride ∧
      (∀ i < 2*P-1, readComplex final.memory out i = (a*f+b*g).coeff i) ∧
      (∀ i < 2*P-1, readComplex final.memory (out+2*stride) i = (c*f+d*g).coeff i) ∧
      (∀ address, address < out ∨ out+4*stride ≤ address → final.memory address = initial.memory address) ∧
      (∀ i, 1024 ≤ i → i ≠ 1100 → i ≠ 1101 → i ≠ 1102 → i ≠ 1103 → i ≠ 1104 →
        i ≠ 1105 → i ≠ 1106 → i ≠ 1110 → i ≠ 1111 → i ≠ 1112 → i ≠ 1113 → i ≠ 1159 →
        final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ 4*NLAToomRootExecution.rootClock k P+44*(2*P-1)+79 := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hStride,hOut2,hWords1,hWords2,hMem,hIx,hReal,hCost⟩ :=
    matrixProgram_correct k hk P asrc bsrc csrc dsrc fsrc gsrc out hP hA hB hC hD hF hG
      a b c d f g ha hb hc hd hf hg {initial with pc := 0} rfl hCount hASrc hBSrc hCSrc hDSrc
      hFSrc hGSrc hOut hAWords hBWords hCWords hDWords hFWords hGWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before (matrixProgram k) after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before (matrixProgram k) after stop final hHalt,
    congrArg (before.length+·) hPc,hStride,hOut2,hWords1,hWords2,hMem,hIx,hReal,hCost⟩

end NLAToomMatrixApplyMachine

end
