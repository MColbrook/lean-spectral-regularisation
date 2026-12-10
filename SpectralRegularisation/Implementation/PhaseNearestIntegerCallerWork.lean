module

public import SpectralRegularisation.Implementation.PhaseNearestIntegerWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseNearestIntegerCaller
open DeterministicSpectralRegularisation NLAPhaseNearestInteger

theorem nearestProgram_in_caller (before after : Program) (stop : Instruction)
    (M : ℕ) (x : ℝ) (s : MachineState) (hpc : s.pc=before.length)
    (hM : s.indices 37000=M) (hx : s.registers 20=x) :
    ∃ ticks final q, execute (embedProgram before nearestProgram after stop) ticks s=some final ∧
      (embedProgram before nearestProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+35 ∧ ticks≤11*Nat.clog 2 (M+1)+21 ∧ final.indices 1=q ∧ q≤M ∧
      (∀ j : ℕ, j≤M → |x-(q:ℝ)|≤|x-(j:ℝ)|) ∧
      final.registers 20=x ∧ final.memory=s.memory ∧
      (∀ i : ℕ, 5 ≤ i → final.indices i=s.indices i) ∧
      (∀ i : ℕ, 23 ≤ i → final.registers i=s.registers i) := by
  let initial : MachineState := {s with pc:=0}
  obtain ⟨ticks,f,q,he,hh,hpf,ht,hq,hqM,hnear,hxout,hm,hi,hr⟩:=
    nearestProgram_correct M x initial rfl hM hx
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length f,q,?_,?_,?_,ht,hq,hqM,hnear,hxout,hm,hi,hr⟩
  · simpa only [hStart] using embedProgram_execute before nearestProgram after stop ticks initial f he
  · exact embedProgram_halt_target before nearestProgram after stop f hh
  · change before.length+f.pc=before.length+35
    rw [hpf]

end NLAPhaseNearestIntegerCaller
