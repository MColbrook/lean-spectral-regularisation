module

public import SpectralRegularisation.Implementation.NewtonStepMachineWork
public import SpectralRegularisation.Implementation.ToomWeightedAccumulateWork

@[expose] public section

/-! Two actual polynomial products followed by a charged complex-array sum.
This is a row primitive for the balanced half-GCD matrix controller. -/

noncomputable section
set_option maxRecDepth 16384

namespace NLAPolynomialRowProductMachine

open DeterministicSpectralRegularisation NLAPolynomialDegree NLANewtonStepMachine Polynomial

theorem getElem_middle {α : Type*} (before middle after : List α) (i : ℕ) (hi : i < middle.length) :
    (before++middle++after)[before.length+i]? = middle[i]? := by
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

def initialCode : Program := [
  .indexLiteral 2 0 1,.indexLiteral 3 2 2,.indexLiteral 4 4 3,.indexLiteral 5 1 4,
  .indexMul 1111 1100 4 5,.indexMul 1112 1100 3 6,.indexSub 1112 1112 5 7,
  .indexAdd 1110 1105 1106 8,.indexAdd 0 1100 2 9,.indexAdd 1 1100 2 10,
  .indexAdd 15 1101 2 11,.indexAdd 16 1103 2 12,.indexAdd 17 1105 2 13,
  .indexAdd 18 1105 1111 14]

def secondBridge (code : Program) : Program := [
  .indexAdd 0 1100 2 (15+code.length),.indexAdd 1 1100 2 (16+code.length),
  .indexAdd 15 1102 2 (17+code.length),.indexAdd 16 1104 2 (18+code.length),
  .indexAdd 17 1110 2 (19+code.length),.indexAdd 18 1110 1111 (20+code.length)]

def accumulateBridge (code : Program) : Program := [
  .indexAdd 0 1112 2 (21+2*code.length),.indexAdd 16 1110 2 (22+2*code.length),
  .indexAdd 17 1105 2 (23+2*code.length),.literal 8 1 (24+2*code.length),
  .literal 9 0 (25+2*code.length)]

def beforeSecondProduct (code : Program) : Program := initialCode ++
  code.map (relocateInstruction 14 (.indexLiteral 2 0 (14+code.length))) ++ secondBridge code

def beforeAccumulate (code : Program) : Program := beforeSecondProduct code ++
  code.map (relocateInstruction (20+code.length) (.indexLiteral 2 0 (20+2*code.length))) ++
  accumulateBridge code

def rowProgram (code : Program) : Program :=
  embedProgram (beforeAccumulate code) NLAToomWeightedAccumulate.accumulateProgram [] .halt

def afterFirstProduct (code : Program) : Program := secondBridge code ++
  code.map (relocateInstruction (20+code.length) (.indexLiteral 2 0 (20+2*code.length))) ++
  accumulateBridge code ++ NLAToomWeightedAccumulate.accumulateProgram.map
    (relocateInstruction (25+2*code.length) .halt)

def afterSecondProduct (code : Program) : Program := accumulateBridge code ++
  NLAToomWeightedAccumulate.accumulateProgram.map (relocateInstruction (25+2*code.length) .halt)

theorem initialCode_length : initialCode.length = 14 := by decide
theorem beforeSecondProduct_length (code : Program) : (beforeSecondProduct code).length = 20+code.length := by
  simp [beforeSecondProduct,initialCode_length,secondBridge]
  omega
theorem beforeAccumulate_length (code : Program) : (beforeAccumulate code).length = 25+2*code.length := by
  simp [beforeAccumulate,beforeSecondProduct_length,accumulateBridge]
  omega
theorem rowProgram_length (code : Program) : (rowProgram code).length = 52+2*code.length := by
  have h : NLAToomWeightedAccumulate.accumulateProgram.length = 27 := by decide
  simp [rowProgram,embedProgram,beforeAccumulate_length,h]
  omega

theorem program_as_firstProduct (code : Program) : rowProgram code =
    embedProgram initialCode code (afterFirstProduct code) (.indexLiteral 2 0 (14+code.length)) := by
  simp only [rowProgram,embedProgram,beforeAccumulate_length,initialCode_length]
  simp [beforeAccumulate,beforeSecondProduct,afterFirstProduct,List.append_assoc]

theorem program_as_secondProduct (code : Program) : rowProgram code =
    embedProgram (beforeSecondProduct code) code (afterSecondProduct code)
      (.indexLiteral 2 0 (20+2*code.length)) := by
  simp only [rowProgram,embedProgram,beforeAccumulate_length,beforeSecondProduct_length]
  simp [beforeAccumulate,afterSecondProduct,List.append_assoc]

def setupState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 3 2
  let ix := Function.update ix 4 4
  let ix := Function.update ix 5 1
  let ix := Function.update ix 1111 (s.indices 1100*4)
  let ix := Function.update ix 1112 (s.indices 1100*2-1)
  let ix := Function.update ix 1110 (s.indices 1105+s.indices 1106)
  let ix := Function.update ix 0 (s.indices 1100)
  let ix := Function.update ix 1 (s.indices 1100)
  let ix := Function.update ix 15 (s.indices 1101)
  let ix := Function.update ix 16 (s.indices 1103)
  let ix := Function.update ix 17 (s.indices 1105)
  {s with pc := 14,indices := Function.update ix 18 (s.indices 1105+s.indices 1100*4)}

def secondReady (code : Program) (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 0 (s.indices 1100)
  let ix := Function.update ix 1 (s.indices 1100)
  let ix := Function.update ix 15 (s.indices 1102)
  let ix := Function.update ix 16 (s.indices 1104)
  let ix := Function.update ix 17 (s.indices 1110)
  {s with pc := 20+code.length,indices := Function.update ix 18 (s.indices 1110+s.indices 1111)}

def accumulateReady (code : Program) (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 0
  let ix := Function.update ix 0 (s.indices 1112)
  let ix := Function.update ix 16 (s.indices 1110)
  let ix := Function.update ix 17 (s.indices 1105)
  let re := Function.update s.registers 8 1
  {s with pc := 25+2*code.length,indices := ix,registers := Function.update re 9 0}

theorem setup_execute (code : Program) (s : MachineState) (hpc : s.pc = 0) :
    execute (rowProgram code) 14 s = some (setupState s) := by
  have hGet : ∀ i : Fin 14, (rowProgram code)[i.val]? = initialCode[i.val]? := by
    rw [program_as_firstProduct code]
    intro i
    fin_cases i <;> rfl
  have h0 := hGet ⟨0,by decide⟩
  have h1 := hGet ⟨1,by decide⟩
  have h2 := hGet ⟨2,by decide⟩
  have h3 := hGet ⟨3,by decide⟩
  have h4 := hGet ⟨4,by decide⟩
  have h5 := hGet ⟨5,by decide⟩
  have h6 := hGet ⟨6,by decide⟩
  have h7 := hGet ⟨7,by decide⟩
  have h8 := hGet ⟨8,by decide⟩
  have h9 := hGet ⟨9,by decide⟩
  have h10 := hGet ⟨10,by decide⟩
  have h11 := hGet ⟨11,by decide⟩
  have h12 := hGet ⟨12,by decide⟩
  have h13 := hGet ⟨13,by decide⟩
  norm_num [initialCode] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  simp [execute,step,hpc,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,setupState]

theorem second_bridge_execute (code : Program) (s : MachineState)
    (hFetch : (rowProgram code)[s.pc]? = some (.indexLiteral 2 0 (14+code.length))) :
    execute (rowProgram code) 7 s = some (secondReady code s) := by
  have hFirst : step (rowProgram code) s = some {s with pc := 14+code.length,indices := Function.update s.indices 2 0} := by
    simp [step,hFetch]
  have hFirstExec : execute (rowProgram code) 1 s = some
      {s with pc := 14+code.length,indices := Function.update s.indices 2 0} := by simpa [execute] using hFirst
  have hGet : ∀ i : Fin 6, (rowProgram code)[(14+i.val)+code.length]? = (secondBridge code)[i.val]? := by
    intro i
    have hShape : rowProgram code =
        (initialCode++code.map (relocateInstruction 14 (.indexLiteral 2 0 (14+code.length)))) ++
        secondBridge code ++ (code.map (relocateInstruction (20+code.length)
          (.indexLiteral 2 0 (20+2*code.length)))++afterSecondProduct code) := by
      rw [program_as_secondProduct]
      simp only [embedProgram]
      rw [beforeSecondProduct_length]
      simp only [beforeSecondProduct,List.append_assoc]
    rw [hShape]
    simpa only [List.length_append,List.length_map,initialCode_length,
      show 14+code.length+i.val = (14+i.val)+code.length by omega] using
      getElem_middle (initialCode++code.map (relocateInstruction 14 (.indexLiteral 2 0 (14+code.length))))
        (secondBridge code) (code.map (relocateInstruction (20+code.length)
          (.indexLiteral 2 0 (20+2*code.length)))++afterSecondProduct code) i.val
        (by simpa only [secondBridge,List.length_cons,List.length_nil] using i.isLt)
  have h0 := hGet ⟨0,by decide⟩
  have h1 := hGet ⟨1,by decide⟩
  have h2 := hGet ⟨2,by decide⟩
  have h3 := hGet ⟨3,by decide⟩
  have h4 := hGet ⟨4,by decide⟩
  have h5 := hGet ⟨5,by decide⟩
  norm_num [secondBridge] at h0 h1 h2 h3 h4 h5
  rw [show 7 = 1+6 by decide,execute_add,hFirstExec,Option.bind_some]
  simp [execute,step,h0,h1,h2,h3,h4,h5,secondReady]

theorem accumulate_bridge_execute (code : Program) (s : MachineState)
    (hFetch : (rowProgram code)[s.pc]? = some (.indexLiteral 2 0 (20+2*code.length))) :
    execute (rowProgram code) 6 s = some (accumulateReady code s) := by
  have hFirst : step (rowProgram code) s = some {s with pc := 20+2*code.length,indices := Function.update s.indices 2 0} := by
    simp [step,hFetch]
  have hFirstExec : execute (rowProgram code) 1 s = some
      {s with pc := 20+2*code.length,indices := Function.update s.indices 2 0} := by simpa [execute] using hFirst
  have hGet : ∀ i : Fin 5, (rowProgram code)[(20+i.val)+2*code.length]? = (accumulateBridge code)[i.val]? := by
    intro i
    have hShape : rowProgram code =
        (beforeSecondProduct code++code.map (relocateInstruction (20+code.length)
          (.indexLiteral 2 0 (20+2*code.length)))) ++ accumulateBridge code ++
        NLAToomWeightedAccumulate.accumulateProgram.map (relocateInstruction (25+2*code.length) .halt) := by
      simp only [rowProgram,embedProgram]
      rw [beforeAccumulate_length]
      simp only [beforeAccumulate,List.append_assoc,List.append_nil]
    rw [hShape]
    have h := getElem_middle (beforeSecondProduct code++code.map (relocateInstruction (20+code.length)
          (.indexLiteral 2 0 (20+2*code.length)))) (accumulateBridge code)
        (NLAToomWeightedAccumulate.accumulateProgram.map (relocateInstruction (25+2*code.length) .halt)) i.val
        (by simpa only [accumulateBridge,List.length_cons,List.length_nil] using i.isLt)
    simpa only [List.length_append,List.length_map,beforeSecondProduct_length,
      show 20+code.length+code.length = 20+2*code.length by omega,
      show 20+2*code.length+i.val = (20+i.val)+2*code.length by omega] using h
  have h0 := hGet ⟨0,by decide⟩
  have h1 := hGet ⟨1,by decide⟩
  have h2 := hGet ⟨2,by decide⟩
  have h3 := hGet ⟨3,by decide⟩
  have h4 := hGet ⟨4,by decide⟩
  norm_num [accumulateBridge] at h0 h1 h2 h3 h4
  rw [show 6 = 1+5 by decide,execute_add,hFirstExec,Option.bind_some]
  simp [execute,step,h0,h1,h2,h3,h4,accumulateReady]

theorem setup_indices (s : MachineState) (i : ℕ) (hi : 1024 ≤ i)
    (h0 : i ≠ 1110) (h1 : i ≠ 1111) (h2 : i ≠ 1112) :
    (setupState s).indices i = s.indices i := by
  simp only [setupState,Function.update_apply]
  split_ifs <;> omega

theorem bridge_indices (code : Program) (s : MachineState) (i : ℕ) (hi : 1024 ≤ i) :
    (secondReady code s).indices i = s.indices i ∧
      (accumulateReady code s).indices i = s.indices i := by
  constructor <;> simp only [secondReady,accumulateReady,Function.update_apply] <;> split_ifs <;> omega

theorem bridge_registers (code : Program) (s : MachineState) (i : ℕ) (hi : 32 ≤ i) :
    (setupState s).registers i = s.registers i ∧
      (secondReady code s).registers i = s.registers i ∧
      (accumulateReady code s).registers i = s.registers i := by
  refine ⟨rfl,rfl,?_⟩
  simp [accumulateReady,Function.update_of_ne (by omega : i ≠ 8),Function.update_of_ne (by omega : i ≠ 9)]

theorem bridge_memory (code : Program) (s : MachineState) :
    (setupState s).memory = s.memory ∧ (secondReady code s).memory = s.memory ∧
      (accumulateReady code s).memory = s.memory := ⟨rfl,rfl,rfl⟩

theorem rowProgram_correct (code : Program) (scratchWords clock : ℕ → ℕ)
    (backend : ProductBackend code scratchWords clock)
    (P asrc bsrc fsrc gsrc out stride : ℕ) (hP : 0 < P)
    (hStride : 4*P+scratchWords P ≤ stride)
    (hA : asrc+2*P ≤ out) (hB : bsrc+2*P ≤ out)
    (hF : fsrc+2*P ≤ out) (hG : gsrc+2*P ≤ out)
    (a b f g : Polynomial ℂ)
    (ha : a.degree < (P : WithBot ℕ)) (hb : b.degree < (P : WithBot ℕ))
    (hf : f.degree < (P : WithBot ℕ)) (hg : g.degree < (P : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = 0)
    (hCount : initial.indices 1100 = P) (hASrc : initial.indices 1101 = asrc)
    (hBSrc : initial.indices 1102 = bsrc) (hFSrc : initial.indices 1103 = fsrc)
    (hGSrc : initial.indices 1104 = gsrc) (hOut : initial.indices 1105 = out)
    (hStep : initial.indices 1106 = stride)
    (hAWords : ∀ i < P, readComplex initial.memory asrc i = a.coeff i)
    (hBWords : ∀ i < P, readComplex initial.memory bsrc i = b.coeff i)
    (hFWords : ∀ i < P, readComplex initial.memory fsrc i = f.coeff i)
    (hGWords : ∀ i < P, readComplex initial.memory gsrc i = g.coeff i) :
    ∃ steps final, execute (rowProgram code) steps initial = some final ∧
      Halted (rowProgram code) final ∧ final.pc = 51+2*code.length ∧
      (∀ i < 2*P-1, readComplex final.memory out i = (a*f+b*g).coeff i) ∧
      (∀ address, address < out ∨ out+2*stride ≤ address → final.memory address = initial.memory address) ∧
      (∀ i, 1024 ≤ i → i ≠ 1110 → i ≠ 1111 → i ≠ 1112 → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ 2*clock P+22*(2*P-1)+32 := by
  have hSetup := setup_execute code initial hpc
  obtain ⟨t1,s1,ex1,stop1,pc1,words1,mem1,ix1,re1,cost1⟩ :=
    backend.run initialCode (afterFirstProduct code) (.indexLiteral 2 0 (14+code.length))
      P asrc fsrc out a f (setupState initial) hP ha hf (Or.inl hA) (Or.inl hF)
      (by simp [setupState,initialCode_length])
      (by simp [setupState,hCount]) (by simp [setupState,hCount])
      (by simp [setupState,hASrc]) (by simp [setupState,hFSrc]) (by simp [setupState,hOut])
      (by simp [setupState,hOut,hCount,Nat.mul_comm]) hAWords hFWords
  rw [←program_as_firstProduct code] at ex1 stop1
  have hBridge1 := second_bridge_execute code s1 stop1
  have hMeta1 (i : ℕ) (hi : 1024 ≤ i) : s1.indices i = (setupState initial).indices i := ix1 i hi
  have hbNow : ∀ i < P, readComplex (secondReady code s1).memory bsrc i = b.coeff i := by
    intro i hi
    exact (prefix_frame P bsrc out (4*P+scratchWords P) (Or.inl hB)
      (by simpa only [Nat.add_assoc,setupState,secondReady] using mem1) i hi).trans (hBWords i hi)
  have hgNow : ∀ i < P, readComplex (secondReady code s1).memory gsrc i = g.coeff i := by
    intro i hi
    exact (prefix_frame P gsrc out (4*P+scratchWords P) (Or.inl hG)
      (by simpa only [Nat.add_assoc,setupState,secondReady] using mem1) i hi).trans (hGWords i hi)
  obtain ⟨t2,s2,ex2,stop2,pc2,words2,mem2,ix2,re2,cost2⟩ :=
    backend.run (beforeSecondProduct code) (afterSecondProduct code) (.indexLiteral 2 0 (20+2*code.length))
      P bsrc gsrc (out+stride) b g (secondReady code s1) hP hb hg
      (Or.inl (by omega)) (Or.inl (by omega))
      (by simp [secondReady,beforeSecondProduct_length])
      (by simp [secondReady,hMeta1,setupState,hCount]) (by simp [secondReady,hMeta1,setupState,hCount])
      (by simp [secondReady,hMeta1,setupState,hBSrc]) (by simp [secondReady,hMeta1,setupState,hGSrc])
      (by simp [secondReady,hMeta1,setupState,hOut,hStep])
      (by simp [secondReady,hMeta1,setupState,hOut,hStep,hCount,Nat.mul_comm,Nat.add_assoc]) hbNow hgNow
  rw [←program_as_secondProduct code] at ex2 stop2
  have hBridge2 := accumulate_bridge_execute code s2 stop2
  have hMeta2 (i : ℕ) (hi : 1024 ≤ i) : s2.indices i = (setupState initial).indices i :=
    (ix2 i hi).trans (((bridge_indices code s1 i hi).1).trans (ix1 i hi))
  have hFirstWords : ∀ i < 2*P-1, readComplex s2.memory out i = (a*f).coeff i := by
    intro i hi
    exact (prefix_frame (2*P-1) out (out+stride) (4*P+scratchWords P) (Or.inl (by omega))
      (by simpa only [Nat.add_assoc,secondReady] using mem2) i hi).trans (words1 i hi)
  obtain ⟨t3,s3,ex3,stop3,pc3,words3,mem3,count3,ix3,re3,cost3⟩ :=
    NLAToomWeightedAccumulate.accumulateProgram_in_caller (beforeAccumulate code) [] .halt
      (2*P-1) (out+stride) out (1:ℂ) (accumulateReady code s2)
      (by simp [accumulateReady,beforeAccumulate_length])
      (by simp [accumulateReady,hMeta2,setupState,hCount,Nat.mul_comm])
      (by simp [accumulateReady,hMeta2,setupState,hOut,hStep])
      (by simp [accumulateReady,hMeta2,setupState,hOut])
      (by apply Complex.ext <;> simp [NLAToomWeightedAccumulate.inputValue,accumulateReady])
      (Or.inl (by omega))
  change execute (rowProgram code) t3 (accumulateReady code s2) = some s3 at ex3
  change Halted (rowProgram code) s3 at stop3
  have e0 := NLAScalarTrialSelector.execute_trans _ 14 t1 initial _ s1 hSetup ex1
  have e1 := NLAScalarTrialSelector.execute_trans _ (14+t1) 7 initial s1 _ e0 hBridge1
  have e2 := NLAScalarTrialSelector.execute_trans _ (14+t1+7) t2 initial _ s2 e1 ex2
  have e3 := NLAScalarTrialSelector.execute_trans _ (14+t1+7+t2) 6 initial s2 _ e2 hBridge2
  have e4 := NLAScalarTrialSelector.execute_trans _ (14+t1+7+t2+6) t3 initial _ s3 e3 ex3
  refine ⟨_,s3,e4,stop3,?_,?_,?_,?_,?_,by omega⟩
  · simp only [beforeAccumulate_length] at pc3
    omega
  · intro i hi
    have h := words3 i hi
    change readComplex s3.memory out i = readComplex s2.memory out i+(1:ℂ)*readComplex s2.memory (out+stride) i at h
    rw [hFirstWords i hi,words2 i hi] at h
    simpa only [one_mul,coeff_add] using h
  · intro address hAddress
    exact (mem3 address (by omega)).trans ((mem2 address (by omega)).trans (mem1 address (by omega)))
  · intro i hi h0 h1 h2
    exact (ix3 i (by omega)).trans (((bridge_indices code s2 i hi).2).trans
      ((ix2 i hi).trans (((bridge_indices code s1 i hi).1).trans
        ((ix1 i hi).trans (setup_indices initial i hi h0 h1 h2)))))
  · intro i hi
    exact (re3 i (by omega)).trans (((bridge_registers code s2 i hi).2.2).trans
      ((re2 i hi).trans (((bridge_registers code s1 i hi).2.1).trans (re1 i hi))))

theorem rowProgram_in_caller (before after : Program) (stop : Instruction) (code : Program) (scratchWords clock : ℕ → ℕ)
    (backend : ProductBackend code scratchWords clock)
    (P asrc bsrc fsrc gsrc out stride : ℕ) (hP : 0 < P)
    (hStride : 4*P+scratchWords P ≤ stride)
    (hA : asrc+2*P ≤ out) (hB : bsrc+2*P ≤ out)
    (hF : fsrc+2*P ≤ out) (hG : gsrc+2*P ≤ out)
    (a b f g : Polynomial ℂ)
    (ha : a.degree < (P : WithBot ℕ)) (hb : b.degree < (P : WithBot ℕ))
    (hf : f.degree < (P : WithBot ℕ)) (hg : g.degree < (P : WithBot ℕ))
    (initial : MachineState) (hpc : initial.pc = before.length)
    (hCount : initial.indices 1100 = P) (hASrc : initial.indices 1101 = asrc)
    (hBSrc : initial.indices 1102 = bsrc) (hFSrc : initial.indices 1103 = fsrc)
    (hGSrc : initial.indices 1104 = gsrc) (hOut : initial.indices 1105 = out)
    (hStep : initial.indices 1106 = stride)
    (hAWords : ∀ i < P, readComplex initial.memory asrc i = a.coeff i)
    (hBWords : ∀ i < P, readComplex initial.memory bsrc i = b.coeff i)
    (hFWords : ∀ i < P, readComplex initial.memory fsrc i = f.coeff i)
    (hGWords : ∀ i < P, readComplex initial.memory gsrc i = g.coeff i) :
    ∃ steps final, execute (embedProgram before (rowProgram code) after stop) steps initial = some final ∧
      (embedProgram before (rowProgram code) after stop)[final.pc]? = some stop ∧ final.pc = before.length+(51+2*code.length) ∧
      (∀ i < 2*P-1, readComplex final.memory out i = (a*f+b*g).coeff i) ∧
      (∀ address, address < out ∨ out+2*stride ≤ address → final.memory address = initial.memory address) ∧
      (∀ i, 1024 ≤ i → i ≠ 1110 → i ≠ 1111 → i ≠ 1112 → final.indices i = initial.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ 2*clock P+22*(2*P-1)+32 := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hWords,hMemory,hIndices,hRegisters,hCost⟩ :=
    rowProgram_correct code scratchWords clock backend P asrc bsrc fsrc gsrc out stride hP hStride
      hA hB hF hG a b f g ha hb hf hg {initial with pc := 0} rfl
      hCount hASrc hBSrc hFSrc hGSrc hOut hStep hAWords hBWords hFWords hGWords
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before (rowProgram code) after stop ticks {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨ticks,relocateState before.length final,hAll,
    embedProgram_halt_target before (rowProgram code) after stop final hHalt,
    congrArg (before.length+·) hPc,hWords,hMemory,hIndices,hRegisters,hCost⟩
end NLAPolynomialRowProductMachine

end
