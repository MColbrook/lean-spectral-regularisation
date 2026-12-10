module

public import SpectralRegularisation.Implementation.IndividualCoordinateMapProgramWork

@[expose] public section

/-! Exact setup, one complete complex-word round, and full scalar/index
frames. The single-word proof needs no array layout or norm premise. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualCoordinateMap
open DeterministicSpectralRegularisation NLAComplexSelectionMemory

def ready (s : MachineState) : MachineState :=
  {s with
    pc:=4
    indices:=Function.update (Function.update (Function.update (Function.update s.indices
      110210 0) 110211 1) 110213 (s.indices 110201)) 110214 (s.indices 110202)}

def bodyResult (s : MachineState) : MachineState :=
  let z:=word s.memory (s.indices 110213) 0
  let value:=mapValue (s.registers 190) (s.registers 191) z
  let regs:=Function.update s.registers 0 z.re
  let regs:=Function.update regs 1 z.im
  let regs:=Function.update regs 2 (z.re*z.re)
  let regs:=Function.update regs 3 (z.im*z.im)
  let regs:=Function.update regs 2 (z.re*z.re+z.im*z.im)
  let regs:=Function.update regs 3 (s.registers 190*s.registers 190)
  let regs:=Function.update regs 4 value.re
  let regs:=Function.update regs 5 value.im
  let idx:=Function.update s.indices 110213 (s.indices 110213+1)
  let idx:=Function.update idx 110213 (s.indices 110213+2)
  let idx:=Function.update idx 110214 (s.indices 110214+1)
  let idx:=Function.update idx 110214 (s.indices 110214+2)
  let idx:=Function.update idx 110210 (s.indices 110210+1)
  {s with
    pc:=4
    registers:=regs
    indices:=idx
    memory:=putWord s.memory (s.indices 110214) 0 value}

def loadState (s : MachineState) : MachineState :=
  let z:=word s.memory (s.indices 110213) 0
  let regs:=Function.update s.registers 0 z.re
  let regs:=Function.update regs 1 z.im
  let regs:=Function.update regs 2 (z.re*z.re)
  let regs:=Function.update regs 3 (z.im*z.im)
  let regs:=Function.update regs 2 (z.re*z.re+z.im*z.im)
  let regs:=Function.update regs 3 (s.registers 190*s.registers 190)
  {s with
    pc:=13
    registers:=regs
    indices:=Function.update (Function.update s.indices 110213 (s.indices 110213+1))
      110213 (s.indices 110213+2)}

def selectState (theta sigma : ℝ) (z : ℂ) (s : MachineState) : MachineState :=
  let value:=mapValue theta sigma z
  {s with
    pc:=18
    registers:=Function.update (Function.update s.registers 4 value.re) 5 value.im}

def storeState (s : MachineState) (value : ℂ) : MachineState :=
  {s with
    pc:=4
    indices:=Function.update (Function.update (Function.update s.indices
      110214 (s.indices 110214+1)) 110214 (s.indices 110214+2)) 110210 (s.indices 110210+1)
    memory:=putWord s.memory (s.indices 110214) 0 value}

theorem setup_correct (s : MachineState) (hp : s.pc=0) :
    execute mapProgram 4 s=some (ready s) := by
  simp [execute,step,mapProgram,hp,ready]

theorem load_correct (s : MachineState) (hp : s.pc=5) (hOne : s.indices 110211=1) :
    execute mapProgram 8 s=some (loadState s) := by
  simp [execute,step,mapProgram,hp,hOne,loadState,word,Nat.add_assoc]

theorem select_correct (s : MachineState) (theta sigma : ℝ) (z : ℂ)
    (hp : s.pc=13) (hRe : s.registers 0=z.re) (hIm : s.registers 1=z.im)
    (hNorm : s.registers 2=Complex.normSq z) (hSquare : s.registers 3=theta^2)
    (hTheta : s.registers 190=theta) (hSigma : s.registers 191=sigma) :
    execute mapProgram 3 s=some (selectState theta sigma z s) := by
  by_cases hSmall : Complex.normSq z<theta^2 <;>
    simp [execute,step,mapProgram,hp,hRe,hIm,hNorm,hSquare,hTheta,hSigma,
      selectState,mapValue,hSmall]

theorem store_correct (s : MachineState) (value : ℂ) (hp : s.pc=18)
    (hOne : s.indices 110211=1) (hRe : s.registers 4=value.re) (hIm : s.registers 5=value.im) :
    execute mapProgram 5 s=some (storeState s value) := by
  simp [execute,step,mapProgram,hp,hOne,hRe,hIm,storeState,putWord,Nat.add_assoc]

theorem body_correct (s : MachineState) (hp : s.pc=5) (hOne : s.indices 110211=1) :
    execute mapProgram 16 s=some (bodyResult s) := by
  let z:=word s.memory (s.indices 110213) 0
  let value:=mapValue (s.registers 190) (s.registers 191) z
  have hl:=load_correct s hp hOne
  have hs:=select_correct (loadState s) (s.registers 190) (s.registers 191) z rfl
    (by simp [loadState,z]) (by simp [loadState,z])
    (by simp [loadState,z,Complex.normSq_apply]) (by simp [loadState,pow_two])
    (by simp [loadState]) (by simp [loadState])
  have ht:=store_correct (selectState (s.registers 190) (s.registers 191) z (loadState s)) value rfl
    (by simpa [selectState,loadState] using hOne) (by simp [selectState,value]) (by simp [selectState,value])
  have he1:=NLAScalarTrialSelector.execute_trans mapProgram 8 3 s (loadState s)
    (selectState (s.registers 190) (s.registers 191) z (loadState s)) hl hs
  have heAll:=NLAScalarTrialSelector.execute_trans mapProgram (8+3) 5 s
    (selectState (s.registers 190) (s.registers 191) z (loadState s))
    (storeState (selectState (s.registers 190) (s.registers 191) z (loadState s)) value) he1 ht
  have hFinal : storeState (selectState (s.registers 190) (s.registers 191) z (loadState s)) value=bodyResult s := by
    simp [storeState,selectState,loadState,bodyResult,z,value]
  simpa only [hFinal] using heAll

theorem ready_values (s : MachineState) :
    (ready s).pc=4 ∧ (ready s).indices 110210=0 ∧ (ready s).indices 110211=1 ∧
      (ready s).indices 110213=s.indices 110201 ∧
      (ready s).indices 110214=s.indices 110202 ∧ (ready s).registers=s.registers ∧
      (ready s).memory=s.memory := by simp [ready]

theorem body_values (s : MachineState) :
    (bodyResult s).pc=4 ∧ (bodyResult s).indices 110210=s.indices 110210+1 ∧
      (bodyResult s).indices 110211=s.indices 110211 ∧
      (bodyResult s).indices 110213=s.indices 110213+2 ∧
      (bodyResult s).indices 110214=s.indices 110214+2 := by simp [bodyResult]

theorem ready_frames (s : MachineState) :
    (∀ i,i≠110210 → i≠110211 → i≠110213 → i≠110214 → (ready s).indices i=s.indices i) ∧
      (ready s).registers=s.registers := by
  constructor
  · intro i h0 h1 h2 h3
    simp [ready,Function.update_of_ne h0,Function.update_of_ne h1,Function.update_of_ne h2,Function.update_of_ne h3]
  · rfl

theorem body_frames (s : MachineState) :
    (∀ i,i≠110210 → i≠110211 → i≠110213 → i≠110214 → (bodyResult s).indices i=s.indices i) ∧
      (∀ r,6 ≤ r → (bodyResult s).registers r=s.registers r) := by
  constructor
  · intro i h0 h1 h2 h3
    simp [bodyResult,Function.update_of_ne h0,Function.update_of_ne h1,Function.update_of_ne h2,Function.update_of_ne h3]
  · intro r hr
    have h0 : r≠0 := by omega
    have h1 : r≠1 := by omega
    have h2 : r≠2 := by omega
    have h3 : r≠3 := by omega
    have h4 : r≠4 := by omega
    have h5 : r≠5 := by omega
    simp [bodyResult,Function.update_of_ne h0,Function.update_of_ne h1,Function.update_of_ne h2,
      Function.update_of_ne h3,Function.update_of_ne h4,Function.update_of_ne h5]

theorem body_memory (s : MachineState) :
    (bodyResult s).memory=putWord s.memory (s.indices 110214) 0
      (mapValue (s.registers 190) (s.registers 191) (word s.memory (s.indices 110213) 0)) := by rfl

end NLAIndividualCoordinateMap
end
