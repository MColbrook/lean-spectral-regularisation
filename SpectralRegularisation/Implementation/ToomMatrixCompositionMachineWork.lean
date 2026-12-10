module

public import SpectralRegularisation.Implementation.ToomMatrixApplyMachineWork

@[expose] public section

/-! Actual polynomial matrix composition by two ordinary column applications.
The recursive balanced half-GCD controller is a separate construction. -/

noncomputable section
set_option maxRecDepth 16384

namespace NLAToomMatrixCompositionMachine

open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
  NLAToomPolynomialRowMachine NLAToomMatrixApplyMachine

attribute [local irreducible] NLAToomMatrixApplyMachine.matrixProgram

def initialCode : Program := [
  .indexLiteral 1180 0 1,
  .indexAdd 1150 1170 1180 2,.indexAdd 1151 1171 1180 3,.indexAdd 1152 1172 1180 4,
  .indexAdd 1153 1173 1180 5,.indexAdd 1154 1174 1180 6,.indexAdd 1155 1175 1180 7,
  .indexAdd 1156 1177 1180 8,.indexAdd 1157 1179 1180 9]

def secondStop (k : ℕ) : Instruction := .indexAdd 1155 1176 1180 (9+(matrixProgram k).length)

def secondBridge (k : ℕ) : Program := [
  .indexAdd 1156 1178 1180 (10+(matrixProgram k).length),
  .indexAdd 1157 1106 1106 (11+(matrixProgram k).length),
  .indexAdd 1157 1157 1157 (12+(matrixProgram k).length),
  .indexAdd 1157 1157 1179 (13+(matrixProgram k).length)]

def beforeSecond (k : ℕ) : Program := initialCode ++
  (matrixProgram k).map (relocateInstruction 9 (secondStop k)) ++ secondBridge k

def compositionProgram (k : ℕ) : Program := embedProgram (beforeSecond k) (matrixProgram k) [] .halt

def afterFirst (k : ℕ) : Program := secondBridge k ++
  (matrixProgram k).map (relocateInstruction (13+(matrixProgram k).length) .halt)

def initialState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 1180 0
  let ix := Function.update ix 1150 (s.indices 1170)
  let ix := Function.update ix 1151 (s.indices 1171)
  let ix := Function.update ix 1152 (s.indices 1172)
  let ix := Function.update ix 1153 (s.indices 1173)
  let ix := Function.update ix 1154 (s.indices 1174)
  let ix := Function.update ix 1155 (s.indices 1175)
  let ix := Function.update ix 1156 (s.indices 1177)
  {s with pc := 9,indices := Function.update ix 1157 (s.indices 1179)}

def secondState (k : ℕ) (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 1155 (s.indices 1176)
  let ix := Function.update ix 1156 (s.indices 1178)
  {s with
    pc := 13+(matrixProgram k).length
    indices := Function.update ix 1157 (4*s.indices 1106+s.indices 1179)}

theorem initialCode_length : initialCode.length = 9 := by decide

theorem beforeSecond_length (k : ℕ) : (beforeSecond k).length = 13+(matrixProgram k).length := by
  simp [beforeSecond,initialCode_length,secondBridge]
  omega

theorem compositionProgram_length (k : ℕ) :
    (compositionProgram k).length = 13+2*(matrixProgram k).length := by
  simp [compositionProgram,embedProgram,beforeSecond_length]
  omega

theorem program_as_first (k : ℕ) : compositionProgram k =
    embedProgram initialCode (matrixProgram k) (afterFirst k) (secondStop k) := by
  simp only [compositionProgram,embedProgram,beforeSecond_length,initialCode_length]
  simp [beforeSecond,afterFirst,List.append_assoc]

theorem initial_execute (k : ℕ) (s : MachineState) (hpc : s.pc = 0) :
    execute (compositionProgram k) 9 s = some (initialState s) := by
  rw [program_as_first]
  simp [execute,step,embedProgram,initialCode,initialState,hpc]

theorem second_instruction (k j : ℕ) (hj : j < (secondBridge k).length) :
    (compositionProgram k)[9+(matrixProgram k).length+j]? = (secondBridge k)[j]? := by
  rw [program_as_first]
  have h := NLAPolynomialRowProductMachine.getElem_middle
    (initialCode++(matrixProgram k).map (relocateInstruction 9 (secondStop k))) (secondBridge k)
    ((matrixProgram k).map (relocateInstruction (13+(matrixProgram k).length) .halt)) j hj
  simpa only [embedProgram,afterFirst,List.append_assoc,List.length_append,List.length_map,
    initialCode_length] using h

theorem second_execute (k : ℕ) (s : MachineState) (hZero : s.indices 1180 = 0)
    (hStop : (compositionProgram k)[s.pc]? = some (secondStop k)) :
    execute (compositionProgram k) 5 s = some (secondState k s) := by
  have h0 : (compositionProgram k)[9+(matrixProgram k).length]? =
      some (.indexAdd 1156 1178 1180 (10+(matrixProgram k).length)) := by
    simpa [secondBridge] using second_instruction k 0 (by simp [secondBridge])
  have h1 : (compositionProgram k)[10+(matrixProgram k).length]? =
      some (.indexAdd 1157 1106 1106 (11+(matrixProgram k).length)) := by
    simpa [secondBridge,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      second_instruction k 1 (by simp [secondBridge])
  have h2 : (compositionProgram k)[11+(matrixProgram k).length]? =
      some (.indexAdd 1157 1157 1157 (12+(matrixProgram k).length)) := by
    simpa [secondBridge,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      second_instruction k 2 (by simp [secondBridge])
  have h3 : (compositionProgram k)[12+(matrixProgram k).length]? =
      some (.indexAdd 1157 1157 1179 (13+(matrixProgram k).length)) := by
    simpa [secondBridge,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      second_instruction k 3 (by simp [secondBridge])
  simp [execute,step,hStop,secondStop,h0,h1,h2,h3,hZero,secondState]
  congr 1
  omega

theorem compositionProgram_correct (k : ℕ) (hk : 2 ≤ k)
    (P asrc bsrc csrc dsrc esrc fsrc gsrc hsrc out : ℕ) (hP : 0 < P)
    (hA : asrc+2*P ≤ out) (hB : bsrc+2*P ≤ out) (hC : csrc+2*P ≤ out) (hD : dsrc+2*P ≤ out)
    (hE : esrc+2*P ≤ out) (hF : fsrc+2*P ≤ out) (hG : gsrc+2*P ≤ out) (hH : hsrc+2*P ≤ out)
    (a b c d e f g h : Polynomial ℂ)
    (ha : a.degree < (P : WithBot ℕ)) (hb : b.degree < (P : WithBot ℕ))
    (hc : c.degree < (P : WithBot ℕ)) (hd : d.degree < (P : WithBot ℕ))
    (he : e.degree < (P : WithBot ℕ)) (hf : f.degree < (P : WithBot ℕ))
    (hg : g.degree < (P : WithBot ℕ)) (hh : h.degree < (P : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = 0)
    (hCount : initial.indices 1170 = P) (hASrc : initial.indices 1171 = asrc)
    (hBSrc : initial.indices 1172 = bsrc) (hCSrc : initial.indices 1173 = csrc)
    (hDSrc : initial.indices 1174 = dsrc) (hESrc : initial.indices 1175 = esrc)
    (hFSrc : initial.indices 1176 = fsrc) (hGSrc : initial.indices 1177 = gsrc)
    (hHSrc : initial.indices 1178 = hsrc) (hOut : initial.indices 1179 = out)
    (hAWords : ∀ i < P, readComplex initial.memory asrc i = a.coeff i)
    (hBWords : ∀ i < P, readComplex initial.memory bsrc i = b.coeff i)
    (hCWords : ∀ i < P, readComplex initial.memory csrc i = c.coeff i)
    (hDWords : ∀ i < P, readComplex initial.memory dsrc i = d.coeff i)
    (hEWords : ∀ i < P, readComplex initial.memory esrc i = e.coeff i)
    (hFWords : ∀ i < P, readComplex initial.memory fsrc i = f.coeff i)
    (hGWords : ∀ i < P, readComplex initial.memory gsrc i = g.coeff i)
    (hHWords : ∀ i < P, readComplex initial.memory hsrc i = h.coeff i) :
    let stride := (4+67*k)*P
    ∃ steps final, execute (compositionProgram k) steps initial = some final ∧
      Halted (compositionProgram k) final ∧ final.pc = 12+2*(matrixProgram k).length ∧
      final.indices 1150 = P ∧ final.indices 1179 = out ∧
      final.indices 1106 = stride ∧ final.indices 1105 = out+6*stride ∧
      (∀ i < 2*P-1, readComplex final.memory out i = (a*e+b*g).coeff i) ∧
      (∀ i < 2*P-1, readComplex final.memory (out+2*stride) i = (c*e+d*g).coeff i) ∧
      (∀ i < 2*P-1, readComplex final.memory (out+4*stride) i = (a*f+b*h).coeff i) ∧
      (∀ i < 2*P-1, readComplex final.memory (out+6*stride) i = (c*f+d*h).coeff i) ∧
      (∀ address, address < out ∨ out+8*stride ≤ address → final.memory address = initial.memory address) ∧
      (∀ i, 1181 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ 8*NLAToomRootExecution.rootClock k P+88*(2*P-1)+172 := by
  let stride := (4+67*k)*P
  have hStride : 4*P ≤ stride := by dsimp [stride]; rw [Nat.add_mul]; omega
  have eSetup := initial_execute k initial hpc
  obtain ⟨t1,s1,e1,stop1,pc1,stride1,out1,words00,words10,mem1,ix1,real1,cost1⟩ :=
    matrixProgram_in_caller initialCode (afterFirst k) (secondStop k) k hk
      P asrc bsrc csrc dsrc esrc gsrc out hP hA hB hC hD hE hG a b c d e g ha hb hc hd he hg
      (initialState initial) (by simp [initialState,initialCode_length])
      (by simp [initialState,hCount]) (by simp [initialState,hASrc]) (by simp [initialState,hBSrc])
      (by simp [initialState,hCSrc]) (by simp [initialState,hDSrc]) (by simp [initialState,hESrc])
      (by simp [initialState,hGSrc]) (by simp [initialState,hOut])
      hAWords hBWords hCWords hDWords hEWords hGWords
  rw [←program_as_first] at e1 stop1
  have hFrame1 (i : ℕ) (hi : 1150 ≤ i) (hne : i ≠ 1159) :
      s1.indices i = (initialState initial).indices i := by apply ix1 i <;> omega
  have hSaved (i : ℕ) (hi : 1170 ≤ i) (hne : i ≠ 1180) : s1.indices i = initial.indices i := by
    rw [hFrame1 i (by omega) (by omega)]
    simp [initialState,Function.update_of_ne hne,
      Function.update_of_ne (by omega : i ≠ 1150),Function.update_of_ne (by omega : i ≠ 1151),
      Function.update_of_ne (by omega : i ≠ 1152),Function.update_of_ne (by omega : i ≠ 1153),
      Function.update_of_ne (by omega : i ≠ 1154),Function.update_of_ne (by omega : i ≠ 1155),
      Function.update_of_ne (by omega : i ≠ 1156),Function.update_of_ne (by omega : i ≠ 1157)]
  have hZero : s1.indices 1180 = 0 := by simpa [initialState] using hFrame1 1180 (by decide) (by decide)
  have hP1 : s1.indices 1150 = P := by simpa [initialState,hCount] using hFrame1 1150 (by decide) (by decide)
  have hA1 : s1.indices 1151 = asrc := by simpa [initialState,hASrc] using hFrame1 1151 (by decide) (by decide)
  have hB1 : s1.indices 1152 = bsrc := by simpa [initialState,hBSrc] using hFrame1 1152 (by decide) (by decide)
  have hC1 : s1.indices 1153 = csrc := by simpa [initialState,hCSrc] using hFrame1 1153 (by decide) (by decide)
  have hD1 : s1.indices 1154 = dsrc := by simpa [initialState,hDSrc] using hFrame1 1154 (by decide) (by decide)
  have eBridge := second_execute k s1 hZero stop1
  have hRead1 (base i : ℕ) (hBase : base+2*P ≤ out) (hi : i < P) :
      readComplex s1.memory base i = readComplex initial.memory base i := by
    apply readComplex_eq_of_below _ _ out base i
    · intro address hAddress
      exact mem1 address (Or.inl hAddress)
    · omega
  obtain ⟨t2,final,e2,stop2,pc2,stride2,out2,words01,words11,mem2,ix2,real2,cost2⟩ :=
    matrixProgram_in_caller (beforeSecond k) [] .halt k hk
      P asrc bsrc csrc dsrc fsrc hsrc (out+4*stride) hP (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) a b c d f h ha hb hc hd hf hh (secondState k s1)
      (by simp [secondState,beforeSecond_length])
      (by simpa [secondState] using hP1) (by simpa [secondState] using hA1)
      (by simpa [secondState] using hB1) (by simpa [secondState] using hC1)
      (by simpa [secondState] using hD1)
      (by simp [secondState,hSaved 1176 (by decide) (by decide),hFSrc])
      (by simp [secondState,hSaved 1178 (by decide) (by decide),hHSrc])
      (by simp [secondState,stride1,hSaved 1179 (by decide) (by decide),hOut,stride,Nat.add_comm])
      (fun i hi => (hRead1 asrc i hA hi).trans (hAWords i hi))
      (fun i hi => (hRead1 bsrc i hB hi).trans (hBWords i hi))
      (fun i hi => (hRead1 csrc i hC hi).trans (hCWords i hi))
      (fun i hi => (hRead1 dsrc i hD hi).trans (hDWords i hi))
      (fun i hi => (hRead1 fsrc i hF hi).trans (hFWords i hi))
      (fun i hi => (hRead1 hsrc i hH hi).trans (hHWords i hi))
  change execute (compositionProgram k) t2 (secondState k s1) = some final at e2
  change Halted (compositionProgram k) final at stop2
  have hFrame2 (i : ℕ) (hi : 1150 ≤ i) (hne : i ≠ 1159) :
      final.indices i = (secondState k s1).indices i := by apply ix2 i <;> omega
  have e01 := NLAScalarTrialSelector.execute_trans _ 9 t1 initial _ s1 eSetup e1
  have e02 := NLAScalarTrialSelector.execute_trans _ (9+t1) 5 initial s1 _ e01 eBridge
  have eAll := NLAScalarTrialSelector.execute_trans _ (9+t1+5) t2 initial _ final e02 e2
  refine ⟨_,final,eAll,stop2,?_,?_,?_,stride2,?_,?_,?_,words01,?_,?_,?_,?_,by omega⟩
  · simp only [beforeSecond_length,matrixProgram_length] at pc2 ⊢
    omega
  · simpa [secondState,hP1] using hFrame2 1150 (by decide) (by decide)
  · simpa [secondState,hSaved 1179 (by decide) (by decide),hOut] using hFrame2 1179 (by decide) (by decide)
  · dsimp [stride] at out2 ⊢
    omega
  · intro i hi
    rw [readComplex_eq_of_below final.memory s1.memory (out+4*stride) out i
      (fun address hAddress => mem2 address (Or.inl hAddress)) (by omega)]
    exact words00 i hi
  · intro i hi
    rw [readComplex_eq_of_below final.memory s1.memory (out+4*stride) (out+2*stride) i
      (fun address hAddress => mem2 address (Or.inl hAddress)) (by omega)]
    exact words10 i hi
  · intro i hi
    have hBase : out+6*stride = out+4*stride+2*((4+67*k)*P) := by dsimp [stride]; omega
    rw [hBase]
    exact words11 i hi
  · intro address hAddress
    rw [mem2 address (by dsimp [stride] at *; omega)]
    exact mem1 address (by dsimp [stride] at *; omega)
  · intro i hi
    rw [hFrame2 i (by omega) (by omega)]
    simp only [secondState,Function.update_of_ne (by omega : i ≠ 1157),
      Function.update_of_ne (by omega : i ≠ 1156),Function.update_of_ne (by omega : i ≠ 1155)]
    exact hSaved i (by omega) (by omega)
  · intro i hi
    exact (real2 i hi).trans (real1 i hi)

theorem compositionProgram_in_caller (before after : Program) (stop : Instruction)
    (k : ℕ) (hk : 2 ≤ k)
    (P asrc bsrc csrc dsrc esrc fsrc gsrc hsrc out : ℕ) (hP : 0 < P)
    (hA : asrc+2*P ≤ out) (hB : bsrc+2*P ≤ out) (hC : csrc+2*P ≤ out) (hD : dsrc+2*P ≤ out)
    (hE : esrc+2*P ≤ out) (hF : fsrc+2*P ≤ out) (hG : gsrc+2*P ≤ out) (hH : hsrc+2*P ≤ out)
    (a b c d e f g h : Polynomial ℂ)
    (ha : a.degree < (P : WithBot ℕ)) (hb : b.degree < (P : WithBot ℕ))
    (hc : c.degree < (P : WithBot ℕ)) (hd : d.degree < (P : WithBot ℕ))
    (he : e.degree < (P : WithBot ℕ)) (hf : f.degree < (P : WithBot ℕ))
    (hg : g.degree < (P : WithBot ℕ)) (hh : h.degree < (P : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hCount : initial.indices 1170 = P) (hASrc : initial.indices 1171 = asrc)
    (hBSrc : initial.indices 1172 = bsrc) (hCSrc : initial.indices 1173 = csrc)
    (hDSrc : initial.indices 1174 = dsrc) (hESrc : initial.indices 1175 = esrc)
    (hFSrc : initial.indices 1176 = fsrc) (hGSrc : initial.indices 1177 = gsrc)
    (hHSrc : initial.indices 1178 = hsrc) (hOut : initial.indices 1179 = out)
    (hAWords : ∀ i < P, readComplex initial.memory asrc i = a.coeff i)
    (hBWords : ∀ i < P, readComplex initial.memory bsrc i = b.coeff i)
    (hCWords : ∀ i < P, readComplex initial.memory csrc i = c.coeff i)
    (hDWords : ∀ i < P, readComplex initial.memory dsrc i = d.coeff i)
    (hEWords : ∀ i < P, readComplex initial.memory esrc i = e.coeff i)
    (hFWords : ∀ i < P, readComplex initial.memory fsrc i = f.coeff i)
    (hGWords : ∀ i < P, readComplex initial.memory gsrc i = g.coeff i)
    (hHWords : ∀ i < P, readComplex initial.memory hsrc i = h.coeff i) :
    let stride := (4+67*k)*P
    ∃ steps final, execute (embedProgram before (compositionProgram k) after stop) steps initial = some final ∧
      (embedProgram before (compositionProgram k) after stop)[final.pc]? = some stop ∧
      final.pc = before.length+(12+2*(matrixProgram k).length) ∧
      final.indices 1150 = P ∧ final.indices 1179 = out ∧
      final.indices 1106 = stride ∧ final.indices 1105 = out+6*stride ∧
      (∀ i < 2*P-1, readComplex final.memory out i = (a*e+b*g).coeff i) ∧
      (∀ i < 2*P-1, readComplex final.memory (out+2*stride) i = (c*e+d*g).coeff i) ∧
      (∀ i < 2*P-1, readComplex final.memory (out+4*stride) i = (a*f+b*h).coeff i) ∧
      (∀ i < 2*P-1, readComplex final.memory (out+6*stride) i = (c*f+d*h).coeff i) ∧
      (∀ address, address < out ∨ out+8*stride ≤ address → final.memory address = initial.memory address) ∧
      (∀ i, 1181 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ 8*NLAToomRootExecution.rootClock k P+88*(2*P-1)+172 := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hPOut,hOutOrig,hStride,hOutLast,h00,h10,h01,h11,hMem,hIx,hReal,hCost⟩ :=
    compositionProgram_correct k hk P asrc bsrc csrc dsrc esrc fsrc gsrc hsrc out hP hA hB hC hD hE hF hG hH
      a b c d e f g h ha hb hc hd he hf hg hh {initial with pc := 0} rfl
      hCount hASrc hBSrc hCSrc hDSrc hESrc hFSrc hGSrc hHSrc hOut
      hAWords hBWords hCWords hDWords hEWords hFWords hGWords hHWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before (compositionProgram k) after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before (compositionProgram k) after stop final hHalt,
    congrArg (before.length+·) hPc,hPOut,hOutOrig,hStride,hOutLast,h00,h10,h01,h11,hMem,hIx,hReal,hCost⟩

end NLAToomMatrixCompositionMachine

end
