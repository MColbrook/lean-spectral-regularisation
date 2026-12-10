module

public import SpectralRegularisation.Implementation.BalancedRecoveryBackExecutionWork

@[expose] public section

/-! Actual arbitrary caller; final stop is fetched and not executed. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryBackCaller
open Polynomial DeterministicSpectralRegularisation NLABalancedRecoveryAffineCache
  NLABalancedRecoveryBackProgram NLABalancedRecoveryBackExecution

theorem backProgram_in_caller (before after : Program) (stop : Instruction) (radix m parentSource k source arena : ℕ) (hRadix : 2 ≤ radix)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=k) (c : ℂ) (r : ℝ) (hr : 0<r)
    (hSeparate : source+2*(k+1) ≤ arena) (s : MachineState) (hpc : s.pc=before.length)
    (hm : s.indices 32000=m) (hParent : s.indices 32002=parentSource) (hk : s.indices 32009=k)
    (hSource : s.indices 16=source) (hArena : s.indices 17=arena)
    (hC : centre s=c) (hR : radius s=r) (hI : inverse s=r⁻¹)
    (hWords : ∀ i<k+1,NLAPolynomialDegree.readComplex s.memory source i=p.coeff i) :
    ∃ ticks final,execute (embedProgram before (backProgram radix) after stop) ticks s=some final ∧ (embedProgram before (backProgram radix) after stop)[final.pc]?=some stop ∧
      ticks ≤ NLARootCirclePreparationExecution.preparationClock radix k+30 ∧
      final.indices 32000=m ∧ final.indices 32002=parentSource ∧ final.indices 16=arena ∧
      final.indices 17=NLARootCirclePreparationProgram.workspaceEnd radix k arena ∧
      final.indices 32003=NLARootCirclePreparationProgram.workspaceEnd radix k arena ∧
      (backPolynomial k c r p).Monic ∧ (backPolynomial k c r p).natDegree=k ∧
      (∀ i<k+1,NLAPolynomialDegree.readComplex final.memory arena i=(backPolynomial k c r p).coeff i) ∧
      centre final=c ∧ radius final=r ∧ inverse final=r⁻¹ ∧
      (∀ x,x<arena ∨ NLARootCirclePreparationProgram.workspaceEnd radix k arena ≤ x → final.memory x=s.memory x) ∧
      (∀ i,3610 ≤ i → i∉privateIndices → final.indices i=s.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨ticks,final,hRun,hHalt,hRest⟩:=backProgram_correct radix m parentSource k source arena hRadix
    p hp hd c r hr hSeparate {s with pc:=0} rfl hm hParent hk hSource hArena hC hR hI hWords
  have he:=embedProgram_execute before (backProgram radix) after stop ticks {s with pc:=0} final hRun
  have hStart : relocateState before.length {s with pc:=0}=s := by
    unfold relocateState
    simp only [Nat.add_zero]
    rw [←hpc]
  rw [hStart] at he
  refine ⟨ticks,relocateState before.length final,he,embedProgram_halt_target before (backProgram radix) after stop final hHalt,?_⟩
  simpa only [relocateState,centre,radius,inverse] using hRest

end NLABalancedRecoveryBackCaller
end
