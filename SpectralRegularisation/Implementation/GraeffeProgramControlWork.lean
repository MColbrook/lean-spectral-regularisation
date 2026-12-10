module

/- Charged controller for antipodal copy, one convolution and even contraction.
   Composition pattern attributed to the polynomial row controller; every
   subprogram is embedded as ordinary instructions in one finite program. -/
public import SpectralRegularisation.Implementation.PolynomialAntipodalProgramWork
public import SpectralRegularisation.Implementation.PolynomialEvenScaleProgramWork

@[expose] public section

noncomputable section
namespace NLAGraeffeProgramControl
open DeterministicSpectralRegularisation
open NLAPolynomialAntipodalMachine NLAPolynomialEvenScaleMachine

def prefixCode : Program := [
  .indexLiteral 3104 0 1,.indexAdd 3100 0 3104 2,
  .indexAdd 3101 15 3104 3,.indexAdd 3102 17 3104 4,
  .indexLiteral 3105 2 5,.indexMul 3106 3100 3105 6,
  .indexAdd 3103 3102 3106 7,.indexAdd 16 3102 3104 8]

def productBridge : Program := [
  .mul 32 0 1 30,.indexAdd 0 3100 3104 31,.indexAdd 1 3100 3104 32,
  .indexAdd 15 3101 3104 33,.indexAdd 16 3102 3104 34,
  .indexAdd 17 3103 3104 35,.indexAdd 18 3106 3106 36,.indexAdd 18 3103 18 37]

def contractionBridge (code : Program) : Program := [
  .indexAdd 0 3100 3104 (38+code.length),
  .indexAdd 15 3103 3104 (39+code.length),
  .indexAdd 16 3101 3104 (40+code.length)]

def tailCode (code : Program) : Program := [
  .indexAdd 17 3102 3104 (60+code.length),.halt]

def beforeProduct : Program := prefixCode ++
  antipodalProgram.map (relocateInstruction 8 (.indexLiteral 3104 0 29)) ++ productBridge

def beforeContraction (code : Program) : Program := beforeProduct ++
  code.map (relocateInstruction 37 (.indexLiteral 3104 0 (37+code.length))) ++ contractionBridge code

def graeffeProgram (code : Program) : Program :=
  embedProgram (beforeContraction code) evenScaleProgram (tailCode code)
    (.indexAdd 15 3101 3104 (59+code.length))

def afterAntipodal (code : Program) : Program := productBridge ++
  code.map (relocateInstruction 37 (.indexLiteral 3104 0 (37+code.length))) ++
  contractionBridge code ++ evenScaleProgram.map (relocateInstruction (40+code.length)
    (.indexAdd 15 3101 3104 (59+code.length))) ++ tailCode code

def afterProduct (code : Program) : Program := contractionBridge code ++
  evenScaleProgram.map (relocateInstruction (40+code.length)
    (.indexAdd 15 3101 3104 (59+code.length))) ++ tailCode code

theorem prefixCode_length : prefixCode.length = 8 := rfl
theorem productBridge_length : productBridge.length = 8 := rfl
theorem beforeProduct_length : beforeProduct.length = 37 := rfl
theorem beforeContraction_length (code : Program) : (beforeContraction code).length = 40+code.length := by
  simp [beforeContraction,beforeProduct_length,contractionBridge]
  omega
theorem graeffeProgram_length (code : Program) : (graeffeProgram code).length = 61+code.length := by
  simp [graeffeProgram,embedProgram,beforeContraction_length,evenScaleProgram_length,tailCode]
  omega

theorem program_as_antipodal (code : Program) : graeffeProgram code =
    embedProgram prefixCode antipodalProgram (afterAntipodal code) (.indexLiteral 3104 0 29) := by
  simp only [graeffeProgram,embedProgram,beforeContraction_length,prefixCode_length]
  simp [beforeContraction,beforeProduct,afterAntipodal,List.append_assoc]

theorem program_as_product (code : Program) : graeffeProgram code =
    embedProgram beforeProduct code (afterProduct code) (.indexLiteral 3104 0 (37+code.length)) := by
  simp only [graeffeProgram,embedProgram,beforeContraction_length,beforeProduct_length]
  simp [beforeContraction,afterProduct,List.append_assoc]

def prefixState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 3104 0
  let ix := Function.update ix 3100 (s.indices 0)
  let ix := Function.update ix 3101 (s.indices 15)
  let ix := Function.update ix 3102 (s.indices 17)
  let ix := Function.update ix 3105 2
  let ix := Function.update ix 3106 (s.indices 0*2)
  let ix := Function.update ix 3103 (s.indices 17+s.indices 0*2)
  {s with pc := 8,indices := Function.update ix 16 (s.indices 17)}

def productReady (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 3104 0
  let ix := Function.update ix 0 (s.indices 3100)
  let ix := Function.update ix 1 (s.indices 3100)
  let ix := Function.update ix 15 (s.indices 3101)
  let ix := Function.update ix 16 (s.indices 3102)
  let ix := Function.update ix 17 (s.indices 3103)
  {s with
    pc := 37
    indices := Function.update ix 18 (s.indices 3103+2*s.indices 3106)
    registers := Function.update s.registers 32 (s.registers 0*s.registers 1)}

def contractionReady (code : Program) (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 3104 0
  let ix := Function.update ix 0 (s.indices 3100)
  let ix := Function.update ix 15 (s.indices 3103)
  {s with pc := 40+code.length,indices := Function.update ix 16 (s.indices 3101)}

def restored (code : Program) (s : MachineState) : MachineState :=
  {s with
    pc := 60+code.length
    indices := Function.update (Function.update s.indices 15 (s.indices 3101)) 17 (s.indices 3102)}

theorem setup_execute (code : Program) (s : MachineState) (hpc : s.pc = 0) :
    execute (graeffeProgram code) 8 s = some (prefixState s) := by
  have hGet : ∀ i : Fin 8, (graeffeProgram code)[i.val]? = prefixCode[i.val]? := by
    rw [program_as_antipodal code]
    intro i
    fin_cases i <;> rfl
  have h0 := hGet ⟨0,by decide⟩;have h1 := hGet ⟨1,by decide⟩
  have h2 := hGet ⟨2,by decide⟩;have h3 := hGet ⟨3,by decide⟩
  have h4 := hGet ⟨4,by decide⟩;have h5 := hGet ⟨5,by decide⟩
  have h6 := hGet ⟨6,by decide⟩;have h7 := hGet ⟨7,by decide⟩
  norm_num [prefixCode] at h0 h1 h2 h3 h4 h5 h6 h7
  simp [execute,step,hpc,h0,h1,h2,h3,h4,h5,h6,h7,prefixState]

theorem getElem_middle {α : Type*} (before middle after : List α) (i : ℕ) (hi : i < middle.length) :
    (before++middle++after)[before.length+i]? = middle[i]? := by
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

theorem product_bridge_execute (code : Program) (s : MachineState)
    (hFetch : (graeffeProgram code)[s.pc]? = some (.indexLiteral 3104 0 29)) :
    execute (graeffeProgram code) 9 s = some (productReady s) := by
  have hFirst : execute (graeffeProgram code) 1 s = some
      {s with pc := 29,indices := Function.update s.indices 3104 0} := by
    simp [execute,step,hFetch]
  let previous := prefixCode++antipodalProgram.map (relocateInstruction 8 (.indexLiteral 3104 0 29))
  have hPrevious : previous.length = 29 := rfl
  have hShape : graeffeProgram code = previous++productBridge++
      (code.map (relocateInstruction 37 (.indexLiteral 3104 0 (37+code.length)))++afterProduct code) := by
    rw [program_as_product]
    simp only [embedProgram,beforeProduct_length]
    simp only [beforeProduct,previous,List.append_assoc]
  have hGet : ∀ i : Fin 8, (graeffeProgram code)[29+i.val]? = productBridge[i.val]? := by
    intro i;rw [hShape,←hPrevious]
    exact getElem_middle _ _ _ i.val (by simpa [productBridge_length] using i.isLt)
  have h0 := hGet ⟨0,by decide⟩;have h1 := hGet ⟨1,by decide⟩
  have h2 := hGet ⟨2,by decide⟩;have h3 := hGet ⟨3,by decide⟩
  have h4 := hGet ⟨4,by decide⟩;have h5 := hGet ⟨5,by decide⟩
  have h6 := hGet ⟨6,by decide⟩;have h7 := hGet ⟨7,by decide⟩
  norm_num [productBridge] at h0 h1 h2 h3 h4 h5 h6 h7
  rw [show 9 = 1+8 by decide,execute_add,hFirst,Option.bind_some]
  simp [execute,step,h0,h1,h2,h3,h4,h5,h6,h7,productReady,two_mul]

theorem contraction_bridge_execute (code : Program) (s : MachineState)
    (hFetch : (graeffeProgram code)[s.pc]? = some (.indexLiteral 3104 0 (37+code.length))) :
    execute (graeffeProgram code) 4 s = some (contractionReady code s) := by
  have hFirst : execute (graeffeProgram code) 1 s = some
      {s with pc := 37+code.length,indices := Function.update s.indices 3104 0} := by
    simp [execute,step,hFetch]
  let previous := beforeProduct++code.map (relocateInstruction 37 (.indexLiteral 3104 0 (37+code.length)))
  have hPrevious : previous.length = 37+code.length := by simp [previous,beforeProduct_length]
  have hShape : graeffeProgram code = previous++contractionBridge code++
      (evenScaleProgram.map (relocateInstruction (40+code.length)
        (.indexAdd 15 3101 3104 (59+code.length)))++tailCode code) := by
    simp only [graeffeProgram,embedProgram,beforeContraction_length]
    simp only [beforeContraction,previous,List.append_assoc]
  have hGet : ∀ i : Fin 3, (graeffeProgram code)[(37+i.val)+code.length]? = (contractionBridge code)[i.val]? := by
    intro i
    rw [show (37+i.val)+code.length = (37+code.length)+i.val by omega,hShape,←hPrevious]
    exact getElem_middle _ _ _ i.val (by simpa [contractionBridge] using i.isLt)
  have h0 := hGet ⟨0,by decide⟩;have h1 := hGet ⟨1,by decide⟩;have h2 := hGet ⟨2,by decide⟩
  norm_num [contractionBridge] at h0 h1 h2
  rw [show 4 = 1+3 by decide,execute_add,hFirst,Option.bind_some]
  simp [execute,step,h0,h1,h2,contractionReady]

theorem restored_execute (code : Program) (s : MachineState)
    (hFetch : (graeffeProgram code)[s.pc]? = some (.indexAdd 15 3101 3104 (59+code.length)))
    (hZero : s.indices 3104 = 0) :
    execute (graeffeProgram code) 2 s = some (restored code s) := by
  have hNext : (graeffeProgram code)[59+code.length]? =
      some (.indexAdd 17 3102 3104 (60+code.length)) := by
    have h := getElem_middle (beforeContraction code++evenScaleProgram.map
      (relocateInstruction (40+code.length) (.indexAdd 15 3101 3104 (59+code.length))))
      (tailCode code) [] 0 (by simp [tailCode])
    simpa [graeffeProgram,embedProgram,beforeContraction_length,evenScaleProgram_length,tailCode,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
  simp [execute,step,hFetch,hNext,hZero,restored]

theorem final_halt (code : Program) : (graeffeProgram code)[60+code.length]? = some .halt := by
  have h := getElem_middle (beforeContraction code++evenScaleProgram.map
    (relocateInstruction (40+code.length) (.indexAdd 15 3101 3104 (59+code.length))))
    (tailCode code) [] 1 (by simp [tailCode])
  simpa [graeffeProgram,embedProgram,beforeContraction_length,evenScaleProgram_length,tailCode,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

end NLAGraeffeProgramControl
end
