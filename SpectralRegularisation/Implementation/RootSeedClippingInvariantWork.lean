module

public import SpectralRegularisation.Implementation.RootSeedClippingStepWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedClippingMachine
open DeterministicSpectralRegularisation

structure LoopInvariant (initial s : MachineState) (k : ℕ) : Prop where
  pc : s.pc=9
  threshold : s.registers 4=(initial.registers 88)^2
  zero : s.registers 5=0
  one : s.indices 48800=1
  stride : s.indices 48803=2*initial.indices 0+2
  counter : s.indices 48802=k
  address : s.indices 48804=initial.indices 15+2*initial.indices 0+k*(2*initial.indices 0+2)
  memory : s.memory=clipFold initial.memory (initial.indices 15) (initial.indices 0) (initial.registers 88) k
  reals : ∀r, 6 ≤ r → s.registers r=initial.registers r
  indices : ∀i, (i < 48800 ∨ 48807 ≤ i) → s.indices i=initial.indices i

structure Output (initial f : MachineState) : Prop where
  memory : f.memory=clipFold initial.memory (initial.indices 15) (initial.indices 0) (initial.registers 88) (initial.indices 0-1)
  reals : ∀r, 6 ≤ r → f.registers r=initial.registers r
  indices : ∀i, (i < 48800 ∨ 48807 ≤ i) → f.indices i=initial.indices i

theorem setup_invariant (s : MachineState) : LoopInvariant s (setupState s) 0 := by
  obtain ⟨h4,h5,hOne,hTwo,hCounter,hStride,hAddress⟩:=setup_values s
  have hf:=setup_frame s
  refine ⟨rfl,h4,h5,hOne,hStride,hCounter,?_,rfl,hf.2.1,hf.2.2⟩
  simpa only [Nat.zero_mul,Nat.add_zero] using hAddress

theorem LoopInvariant.next {initial s : MachineState} {k : ℕ} (h : LoopInvariant initial s k) :
    LoopInvariant initial (iterationState s) (k+1) := by
  have hr:=iteration_frame s
  have hv:=iteration_values s
  have heta : s.registers 88=initial.registers 88:=h.reals 88 (by omega)
  constructor
  · rfl
  · exact (hr.1 4 (by decide) (by decide) (by decide) (by decide)).trans h.threshold
  · exact (hr.1 5 (by decide) (by decide) (by decide) (by decide)).trans h.zero
  · exact (hr.2 48800 (by decide) (by decide) (by decide) (by decide)).trans h.one
  · exact (hr.2 48803 (by decide) (by decide) (by decide) (by decide)).trans h.stride
  · exact hv.1.trans (congrArg (fun i => i+1) h.counter)
  · rw [hv.2.1,h.address,h.stride]
    ring
  · rw [hv.2.2,h.memory,h.address,heta]
    rfl
  · intro r hr'
    exact (hr.1 r (by omega) (by omega) (by omega) (by omega)).trans (h.reals r hr')
  · intro i hi
    exact (hr.2 i (by omega) (by omega) (by omega) (by omega)).trans (h.indices i hi)

end NLARootSeedClippingMachine
end
