module

public import SpectralRegularisation.Implementation.PhaseMultipointEvaluationWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseMultipointArgmax
open DeterministicSpectralRegularisation
open NLAPhaseMultipointProgram NLAPhaseMultipointMetadata NLAPhaseMultipointCode NLAPhaseMultipointGrid

theorem argmax_call (k N psrc B output : ℕ) (radius : ℝ) (p : Polynomial ℂ)
    (s : MachineState) (hp : s.pc=address k 7) (hCache : Cache N psrc B s)
    (hCount : s.indices 0=sampleCount N) (hBase : s.indices 5=output)
    (hValues : ∀ i : ℕ, i<sampleCount N → NLAPolynomialDegree.readComplex s.memory output i=
      p.eval (NLACayleyGridMachine.flatSample (mesh N) radius i)) :
    ∃ ticks f j,execute (phaseProgram k) ticks s=some f ∧ f.pc=address k 8 ∧
      ticks≤12*sampleCount N+8 ∧ j<sampleCount N ∧ f.indices 4=j ∧ Cache N psrc B f ∧
      (∀ i : ℕ, i<sampleCount N → ‖p.eval (NLACayleyGridMachine.flatSample (mesh N) radius i)‖≤
        ‖p.eval (NLACayleyGridMachine.flatSample (mesh N) radius j)‖) ∧
      f.memory=s.memory ∧ (∀ i : ℕ, 38100 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 5 ≤ r → f.registers r=s.registers r) := by
  have hPos : 0<sampleCount N := by unfold sampleCount;omega
  have hWords : ∀ i<sampleCount N,s.memory (output+2*i)=
      (p.eval (NLACayleyGridMachine.flatSample (mesh N) radius i)).re ∧
      s.memory (output+2*i+1)=(p.eval (NLACayleyGridMachine.flatSample (mesh N) radius i)).im := by
    intro i hi
    exact NLAPhaseMultipointEvaluation.read_complex_parts s.memory output i _ (hValues i hi)
  obtain ⟨t,u,j,he,hs,ht,hj,hq,hscore,hmax,hfirst,hmem,h0,h5,hi,hr⟩:=
    NLAComplexArgmax.argmax_in_caller (beforeBlocks k 7) (afterBlocks k 7)
      (.copy 0 0 (address k 8)) (sampleCount N) output hPos
      (fun i=>p.eval (NLACayleyGridMachine.flatSample (mesh N) radius i)) s
      (by simpa only [beforeBlocks_length k 7 (by decide)] using hp) hCount hBase hWords
  rw [←program_at_call k 7 8 NLAComplexArgmax.argmaxProgram (by decide) rfl] at he hs
  refine ⟨t+1,callResult k 8 u,j,?_,rfl,by omega,hj,hq,?_,hmax,hmem,?_,hr⟩
  · rw [execute_add,he,Option.bind_some];exact copy_jump k 8 u hs
  · exact cache_transfer N psrc B s _ hCache (by intro i hn;apply hi;omega)
  · intro i hn;exact hi i (by omega)

def selectionKernel : Program := [
  .indexMul 38007 4 38012 1,.indexAdd 38007 38002 38007 2,.read 4 38007 3,
  .indexAdd 38007 38007 38011 4,.read 5 38007 5,.indexAdd 1 4 38010 6,.halt]
def selectedState (s : MachineState) (B j : ℕ) : MachineState :=
  {s with
    pc:=6
    indices:=Function.update (Function.update s.indices 38007 (B+2*j+1)) 1 j
    registers:=Function.update (Function.update s.registers 4 (s.memory (B+2*j))) 5 (s.memory (B+2*j+1))}

theorem selectionKernel_execute (B j : ℕ) (s : MachineState) (hp : s.pc=0)
    (hJ : s.indices 4=j) (hBase : s.indices 38002=B)
    (hZero : s.indices 38010=0) (hOne : s.indices 38011=1) (hTwo : s.indices 38012=2) :
    execute selectionKernel 6 s=some (selectedState s B j) := by
  simp [execute,step,selectionKernel,selectedState,hp,hJ,hBase,hZero,hOne,hTwo,Nat.mul_comm,Nat.add_assoc]

theorem as_selection_embed (k : ℕ) :
    phaseProgram k=embedProgram (beforeBlocks k 8) selectionKernel [] .halt := by
  rw [as_selection]
  simp [embedProgram,beforeBlocks_length k 8 (by decide),selectionKernel,selectionCode,relocateInstruction]

theorem selection_call (k N psrc B j : ℕ) (s : MachineState) (hp : s.pc=address k 8)
    (hCache : Cache N psrc B s) (hJ : s.indices 4=j) :
    ∃ f,execute (phaseProgram k) 6 s=some f ∧ Halted (phaseProgram k) f ∧
      f.pc=address k 8+6 ∧ f.indices 1=j ∧
      f.registers 4=s.memory (B+2*j) ∧ f.registers 5=s.memory (B+2*j+1) ∧
      f.memory=s.memory ∧ (∀ i : ℕ, 38100 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 41 ≤ r → f.registers r=s.registers r) := by
  let initial : MachineState:={s with pc:=0}
  have he:=selectionKernel_execute B j initial rfl hJ hCache.points hCache.zero hCache.one hCache.two
  have hh : Halted selectionKernel (selectedState initial B j) := by simp [Halted,selectionKernel,selectedState]
  have hstart : relocateState (beforeBlocks k 8).length initial=s := by
    cases s;simp_all only [initial,relocateState,beforeBlocks_length k 8 (by decide),Nat.add_zero]
  have hc:=embedProgram_execute (beforeBlocks k 8) selectionKernel [] .halt 6 initial (selectedState initial B j) he
  rw [hstart,←as_selection_embed] at hc
  have hs:=embedProgram_halt_target (beforeBlocks k 8) selectionKernel [] .halt (selectedState initial B j) hh
  rw [←as_selection_embed] at hs
  refine ⟨relocateState (beforeBlocks k 8).length (selectedState initial B j),hc,hs,?_,?_,?_,?_,rfl,?_,?_⟩
  · simp [relocateState,selectedState,beforeBlocks_length k 8 (by decide)]
  · simp [relocateState,selectedState]
  · simp [relocateState,selectedState,initial]
  · simp [relocateState,selectedState,initial]
  · intro i hi
    simp [relocateState,selectedState,initial,Function.update_of_ne (by omega : i≠1),Function.update_of_ne (by omega : i≠38007)]
  · intro r hr
    simp [relocateState,selectedState,initial,Function.update_of_ne (by omega : r≠4),Function.update_of_ne (by omega : r≠5)]

end NLAPhaseMultipointArgmax
