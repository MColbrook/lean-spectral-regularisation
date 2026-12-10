module

public import SpectralRegularisation.Implementation.RootMeanAlgebraWork
public import SpectralRegularisation.Implementation.RootDistanceOrderWork
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

/-! Fourteen charged ordinary instructions compute the root mean from the
subleading coefficient. Inputs are degree in index0, coefficient base in15,
and raw coefficient words. There is no supplied mean, root table or trace. -/
noncomputable section
set_option autoImplicit false
namespace NLARootMeanMachine
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootShellMass NLARootMeanAlgebra
open scoped BigOperators

def meanProgram : Program := [
  .indexLiteral 4800 1 1,.indexLiteral 4801 2 2,
  .indexSub 4802 0 4800 3,.indexMul 4802 4801 4802 4,.indexAdd 4802 15 4802 5,
  .read 0 4802 6,.indexAdd 4803 4802 4800 7,.read 1 4803 8,
  .indexToReal 2 0 9,.literal 3 0 10,.sub 0 3 0 11,.sub 1 3 1 12,
  .div 0 0 2 13,.div 1 1 2 14,.halt]

def meanState (s : MachineState) : MachineState :=
  let m:=s.indices 0
  let address:=s.indices 15+2*(m-1)
  {s with
    pc:=14
    indices:=Function.update (Function.update (Function.update (Function.update s.indices
      4800 1) 4801 2) 4802 address) 4803 (address+1)
    registers:=Function.update (Function.update (Function.update (Function.update s.registers
      2 (m:ℝ)) 3 0) 0 (-s.memory address/(m:ℝ))) 1 (-s.memory (address+1)/(m:ℝ))}

def meanCentre (s : MachineState) : ℂ := ⟨s.registers 0,s.registers 1⟩

theorem meanProgram_length : meanProgram.length=15 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem meanProgram_execute (m : ℕ) (hm : 0 < m) (s : MachineState)
    (hpc : s.pc=0) (hCount : s.indices 0=m) : execute meanProgram 14 s=some (meanState s) := by
  have hmR : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  simp (config := {maxSteps:=1000000}) [execute,step,meanProgram,meanState,hpc,hCount,hmR]
  funext r
  by_cases h0 : r=0 <;> by_cases h1 : r=1 <;> by_cases h2 : r=2 <;> by_cases h3 : r=3 <;>
    simp_all [Function.update_apply]

theorem meanState_value (m source : ℕ) (s : MachineState) (hCount : s.indices 0=m)
    (hSource : s.indices 15=source) :
    meanCentre (meanState s)= -readComplex s.memory source (m-1)/(m:ℂ) := by
  have hCast : (m:ℂ)=((m:ℝ):ℂ) := by simp
  rw [hCast]
  apply Complex.ext <;>
    simp [meanCentre,meanState,hCount,hSource,readComplex]

theorem meanState_frames (s : MachineState) :
    (meanState s).memory=s.memory ∧
      (∀ i, i < 4800 ∨ 4804 ≤ i → (meanState s).indices i=s.indices i) ∧
      (∀ r, 4 ≤ r → (meanState s).registers r=s.registers r) := by
  refine ⟨rfl,?_,?_⟩
  · intro i hi
    have h0 : i≠4800 := by omega
    have h1 : i≠4801 := by omega
    have h2 : i≠4802 := by omega
    have h3 : i≠4803 := by omega
    simp [meanState,Function.update_of_ne,h0,h1,h2,h3]
  · intro r hr
    have h0 : r≠0 := by omega
    have h1 : r≠1 := by omega
    have h2 : r≠2 := by omega
    have h3 : r≠3 := by omega
    simp [meanState,Function.update_of_ne,h0,h1,h2,h3]

theorem meanProgram_correct (m source : ℕ) (hm : 0 < m) (p : ℂ[X])
    (hMonic : p.Monic) (hDegree : p.natDegree=m) (hDisk : ∀ z, p.IsRoot z → ‖z‖ ≤ 1)
    (s : MachineState) (hpc : s.pc=0) (hCount : s.indices 0=m) (hSource : s.indices 15=source)
    (hWords : ∀ i < m+1, readComplex s.memory source i=p.coeff i) :
    ∃ roots : Fin m → ℂ, p=∏ i, (X-C (roots i)) ∧ (∀ i, ‖roots i‖ ≤ 1) ∧
    ∃ final, execute meanProgram 14 s=some final ∧ Halted meanProgram final ∧ final.pc=14 ∧
      meanCentre final=rootMean roots ∧ ‖meanCentre final‖ ≤ 1 ∧ final.memory=s.memory ∧
      (∀ i, i < 4800 ∨ 4804 ≤ i → final.indices i=s.indices i) ∧
      (∀ r, 4 ≤ r → final.registers r=s.registers r) := by
  obtain ⟨roots,hFactor,hOrder,hUnit⟩:=NLARootDistanceOrder.exists_ordered_unit_disk_factorization
    p 0 hMonic hDegree hDisk
  have hValue : meanCentre (meanState s)=rootMean roots := by
    rw [meanState_value m source s hCount hSource,hWords (m-1) (by omega),
      ←mean_eq_subleading p roots hm hFactor]
  refine ⟨roots,hFactor,hUnit,meanState s,meanProgram_execute m hm s hpc hCount,?_,rfl,
    hValue,?_,(meanState_frames s).1,(meanState_frames s).2.1,(meanState_frames s).2.2⟩
  · simp [Halted,meanProgram,meanState]
  · rw [hValue]
    exact mean_norm_le_one roots hm hUnit

theorem meanProgram_in_caller (before after : Program) (stop : Instruction)
    (m source : ℕ) (hm : 0 < m) (p : ℂ[X])
    (hMonic : p.Monic) (hDegree : p.natDegree=m) (hDisk : ∀ z, p.IsRoot z → ‖z‖ ≤ 1)
    (s : MachineState) (hpc : s.pc=before.length) (hCount : s.indices 0=m) (hSource : s.indices 15=source)
    (hWords : ∀ i < m+1, readComplex s.memory source i=p.coeff i) :
    ∃ roots : Fin m → ℂ, p=∏ i, (X-C (roots i)) ∧ (∀ i, ‖roots i‖ ≤ 1) ∧
    ∃ final, execute (embedProgram before meanProgram after stop) 14 s=some final ∧
      (embedProgram before meanProgram after stop)[final.pc]?=some stop ∧ final.pc=before.length+14 ∧
      meanCentre final=rootMean roots ∧ ‖meanCentre final‖ ≤ 1 ∧ final.memory=s.memory ∧
      (∀ i, i < 4800 ∨ 4804 ≤ i → final.indices i=s.indices i) ∧
      (∀ r, 4 ≤ r → final.registers r=s.registers r) := by
  obtain ⟨roots,hFactor,hUnit,result,he,hh,hp,hValue,hBound,hMemory,hIndices,hReals⟩:=
    meanProgram_correct m source hm p hMonic hDegree hDisk {s with pc:=0} rfl hCount hSource hWords
  have hStart : relocateState before.length {s with pc:=0}=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hCall:=embedProgram_execute before meanProgram after stop 14 {s with pc:=0} result he
  rw [hStart] at hCall
  exact ⟨roots,hFactor,hUnit,relocateState before.length result,hCall,
    embedProgram_halt_target before meanProgram after stop result hh,congrArg (before.length+·) hp,
    hValue,hBound,hMemory,hIndices,hReals⟩

end NLARootMeanMachine
end
