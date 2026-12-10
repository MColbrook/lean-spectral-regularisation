module

public import SpectralRegularisation.Implementation.RootSeedKrylovKernelWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedKrylovMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

def fillSetupState (s : MachineState) : MachineState :=
  let r:=Function.update (Function.update s.registers 8 0) 9 0
  let i:=Function.update (Function.update s.indices 0 (s.indices 60000+s.indices 60009)) 16 (s.indices 60004+s.indices 60009)
  {s with pc:=4,registers:=r,indices:=i}

def firstOneState (s : MachineState) : MachineState :=
  let r:=Function.update s.registers 0 1
  let m:=Function.update s.memory (s.indices 60004) 1
  {s with pc:=2,registers:=r,memory:=m}

theorem fillSetup_execute (s : MachineState) (hpc : s.pc=0) :
    execute fillSetupProgram 4 s=some (fillSetupState s) ∧ Halted fillSetupProgram (fillSetupState s) := by
  constructor
  · simp [execute,step,fillSetupProgram,fillSetupState,hpc,Function.update_apply]
  · rfl

theorem firstOne_execute (s : MachineState) (hpc : s.pc=0) :
    execute firstOneProgram 2 s=some (firstOneState s) ∧ Halted firstOneProgram (firstOneState s) := by
  constructor
  · simp [execute,step,firstOneProgram,firstOneState,hpc,Function.update_apply]
  · rfl

theorem fillSetup_cache {initial s : MachineState} (h : Cache initial s) :
    Cache initial (fillSetupState s) := by
  apply h.preserved
  intro i hi
  have h0 : i ≠ 0 := by unfold cacheIndex at hi;omega
  have h16 : i ≠ 16 := by unfold cacheIndex at hi;omega
  simp [fillSetupState,Function.update_apply,h0,h16]

theorem fillSetup_values {initial s : MachineState} (h : Cache initial s) :
    (fillSetupState s).indices 0=initial.indices 0 ∧
    (fillSetupState s).indices 16=initial.indices 18 ∧
    (⟨(fillSetupState s).registers 8,(fillSetupState s).registers 9⟩:ℂ)=0 := by
  simp [fillSetupState,Function.update_apply,h.zero,h.count,h.xbase] <;> rfl

theorem capture_high (s : MachineState) (i : ℕ) (hi : 60100 ≤ i) :
    (run captureAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hAll : ∀a ∈ captureAssignments, destination a ≤ 60009 := by
    simp [captureAssignments,destination]
  have hs := hAll a ha
  omega

theorem fillSetup_frame (s : MachineState) :
    (fillSetupState s).memory=s.memory ∧
    (∀i, 60000 ≤ i → (fillSetupState s).indices i=s.indices i) ∧
    (∀r, 10 ≤ r → (fillSetupState s).registers r=s.registers r) := by
  refine ⟨rfl,?_,?_⟩
  · intro i hi
    simp [fillSetupState,Function.update_apply,show i ≠ 0 by omega,show i ≠ 16 by omega]
  · intro r hr
    simp [fillSetupState,Function.update_apply,show r ≠ 8 by omega,show r ≠ 9 by omega]

theorem firstOne_frame (s : MachineState) :
    (∀a, a ≠ s.indices 60004 → (firstOneState s).memory a=s.memory a) ∧
    (firstOneState s).indices=s.indices ∧
    (∀r, 1 ≤ r → (firstOneState s).registers r=s.registers r) := by
  refine ⟨?_,rfl,?_⟩
  · intro a ha
    simp [firstOneState,Function.update_apply,ha]
  · intro r hr
    simp [firstOneState,Function.update_apply,show r ≠ 0 by omega]

theorem firstOne_words (N X : ℕ) (s : MachineState) (hX : s.indices 60004=X)
    (hw : ∀j < N, NLAPolynomialDegree.readComplex s.memory X j=0) :
    ∀j < N, NLAPolynomialDegree.readComplex (firstOneState s).memory X j=
      if j=0 then 1 else 0 := by
  intro j hj
  by_cases hz : j=0
  · subst j
    have him := congrArg Complex.im (hw 0 hj)
    simp only [NLAPolynomialDegree.readComplex,Complex.zero_im,Nat.mul_zero,Nat.add_zero] at him
    apply Complex.ext <;> simp [NLAPolynomialDegree.readComplex,firstOneState,hX,
      Function.update_apply,him]
  · have h0 : X+2*j ≠ X := by omega
    have h1 : X+2*j+1 ≠ X := by omega
    simpa [NLAPolynomialDegree.readComplex,firstOneState,hX,Function.update_apply,h0,h1,hz]
      using hw j hj

end NLARootSeedKrylovMachine
end
