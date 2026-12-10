module

public import SpectralRegularisation.Implementation.PhaseRealFloorExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseRealFloorCaller
open DeterministicSpectralRegularisation NLAPhaseRealFloor NLAPhaseRealFloorExecution

theorem floorProgram_in_caller (before after : Program) (stop : Instruction)
    (M : ℕ) (x : ℝ) (s : MachineState) (hpc : s.pc=before.length)
    (hM : s.indices 37000=M) (hX : s.registers 20=x)
    (hx : 0≤x) (hxUpper : x<(M+1:ℕ)) :
    ∃ ticks final q,execute (embedProgram before floorProgram after stop) ticks s=some final ∧
      (embedProgram before floorProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+20 ∧ ticks≤11*Nat.clog 2 (M+1)+11 ∧
      final.indices 1=q ∧ q≤M ∧ (q:ℝ)≤x ∧ x<(q:ℝ)+1 ∧ final.memory=s.memory ∧
      (∀ i : ℕ, 5 ≤ i → final.indices i=s.indices i) ∧
      (∀ i : ℕ, 4 ≤ i → final.registers i=s.registers i) := by
  let initial : MachineState := {s with pc:=0}
  obtain ⟨ticks,f,q,he,hh,hpf,ht,hq,hqM,hlo,hhi,hm,hi,hr⟩:=
    floorProgram_correct M x initial rfl hM hX hx hxUpper
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length f,q,?_,?_,?_,ht,hq,hqM,hlo,hhi,hm,hi,hr⟩
  · simpa only [hStart] using embedProgram_execute before floorProgram after stop ticks initial f he
  · exact embedProgram_halt_target before floorProgram after stop f hh
  · change before.length+f.pc=before.length+20
    rw [hpf]

end NLAPhaseRealFloorCaller
