module

public import SpectralRegularisation

@[expose] public section

/-! Eight charged field instructions for the reciprocal affine change.
The radius/inverse cache is inherited from the executed forward preparation. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryAffineCache
open DeterministicSpectralRegularisation

def transformProgram : Program := [
  .literal 0 (-1) 1,.mul 6100 6100 6103 2,.mul 6100 6100 0 3,
  .mul 6101 6101 6103 4,.mul 6101 6101 0 5,
  .copy 1 6102 6,.copy 6102 6103 7,.copy 6103 1 8,.halt]

def transformed (s : MachineState) : MachineState :=
  let a := Function.update s.registers 0 (-1)
  let b := Function.update a 6100 (-(s.registers 6100*s.registers 6103))
  let c := Function.update b 6101 (-(s.registers 6101*s.registers 6103))
  let d := Function.update c 1 (s.registers 6102)
  let e := Function.update d 6102 (s.registers 6103)
  {s with pc:=8,registers:=Function.update e 6103 (s.registers 6102)}

def centre (s : MachineState) : ℂ := ⟨s.registers 6100,s.registers 6101⟩
def radius (s : MachineState) : ℝ := s.registers 6102
def inverse (s : MachineState) : ℝ := s.registers 6103

theorem transformProgram_correct (s : MachineState) (hpc : s.pc=0) :
    execute transformProgram 8 s=some (transformed s) ∧ Halted transformProgram (transformed s) ∧
      (transformed s).memory=s.memory ∧ (transformed s).indices=s.indices ∧
      (∀ i,2 ≤ i → i∉[6100,6101,6102,6103] → (transformed s).registers i=s.registers i) := by
  refine ⟨?_,?_,rfl,rfl,?_⟩
  · simp [execute,step,transformProgram,transformed,hpc]
  · simp [Halted,transformProgram,transformed]
  · intro i hi hnot
    have hi0 : i≠0 := by omega
    have hi1 : i≠1 := by omega
    simp_all [transformed]

theorem cache_models (s : MachineState) :
    centre (transformed s)=-(centre s)*(inverse s:ℂ) ∧
      radius (transformed s)=inverse s ∧ inverse (transformed s)=radius s := by
  refine ⟨?_,?_,?_⟩
  · apply Complex.ext <;> simp [centre,inverse,transformed]
  · simp [radius,inverse,transformed]
  · simp [radius,inverse,transformed]

theorem involutive_cache (s : MachineState) (hProduct : radius s*inverse s=1) :
    centre (transformed (transformed s))=centre s ∧
      radius (transformed (transformed s))=radius s ∧
      inverse (transformed (transformed s))=inverse s := by
  refine ⟨?_,?_,?_⟩
  · rw [(cache_models (transformed s)).1,(cache_models s).1,(cache_models s).2.2]
    have hc : (inverse s:ℂ)*(radius s:ℂ)=1 := by
      norm_cast
      nlinarith
    calc
      -(-(centre s)*(inverse s:ℂ))*(radius s:ℂ)=centre s*((inverse s:ℂ)*(radius s:ℂ)) := by ring
      _=centre s := by rw [hc];ring
  · rw [(cache_models (transformed s)).2.1,(cache_models s).2.2]
  · rw [(cache_models (transformed s)).2.2,(cache_models s).2.1]

theorem positive_cache (s : MachineState) (hRadius : 0<radius s) (hInverse : inverse s=1/radius s) :
    0<radius (transformed s) ∧ inverse (transformed s)=1/radius (transformed s) := by
  rw [(cache_models s).2.1,(cache_models s).2.2,hInverse]
  exact ⟨one_div_pos.mpr hRadius,by rw [one_div_one_div]⟩

end NLABalancedRecoveryAffineCache
end
