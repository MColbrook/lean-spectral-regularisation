module

public import SpectralRegularisation.Implementation.PhaseNodeExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseNodeCaller
open DeterministicSpectralRegularisation NLAPhaseNodeProgram NLAPhaseNodeExecution
open NLAScalarNodeAvoidance

theorem nodeProgram_in_caller (before after : Program) (stop : Instruction)
    (M : ℕ) (D : ℝ) (hD : 1≤D) (hSpacing : 2*(M:ℝ)≤D)
    (a b : ℂ) (s : MachineState) (hpc : s.pc=before.length) (hM : s.indices 37000=M)
    (haR : s.registers 27=a.re) (haI : s.registers 28=a.im)
    (hbR : s.registers 29=b.re) (hbI : s.registers 30=b.im) (hWord : s.registers 31=D) :
    ∃ ticks final q,execute (embedProgram before nodeProgram after stop) ticks s=some final ∧
      (embedProgram before nodeProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+79 ∧ ticks≤11*Nat.clog 2 (M+1)+62 ∧
      final.indices 1=q ∧ q≤M ∧ final.indices 37001≤1 ∧
      (∀ j : ℕ, j≤M → (j≠q ∨ final.indices 37001=0) →
        trialThreshold D a≤‖trialValue D j a b‖) ∧ final.memory=s.memory ∧
      (∀ i : ℕ, 5 ≤ i → i≠37001 → final.indices i=s.indices i) ∧
      (∀ r : ℕ, 27 ≤ r → final.registers r=s.registers r) := by
  let initial : MachineState := {s with pc:=0}
  obtain ⟨ticks,f,q,he,hh,hpf,ht,hq,hqM,hflag,hpasses,hm,hi,hr⟩:=
    nodeProgram_correct M D hD hSpacing a b initial rfl hM haR haI hbR hbI hWord
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length f,q,?_,?_,?_,ht,hq,hqM,hflag,hpasses,hm,hi,hr⟩
  · simpa only [hStart] using embedProgram_execute before nodeProgram after stop ticks initial f he
  · exact embedProgram_halt_target before nodeProgram after stop f hh
  · change before.length+f.pc=before.length+79
    rw [hpf]

end NLAPhaseNodeCaller
