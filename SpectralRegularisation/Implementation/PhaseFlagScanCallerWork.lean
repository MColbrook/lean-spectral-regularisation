module

public import SpectralRegularisation.Implementation.PhaseFlagScanWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseFlagScanCaller
open DeterministicSpectralRegularisation NLAPhaseFlagScan

theorem scanProgram_in_caller (before after : Program) (stop : Instruction)
    (M base : ℕ) (s : MachineState) (hp : s.pc=before.length)
    (hb : s.indices 37021=base)
    (hbits : ∀ j : ℕ, j≤M → s.memory (base+j)=0 ∨ s.memory (base+j)=1)
    (hhole : ∃ j : ℕ, j≤M ∧ s.memory (base+j)=0) :
    ∃ ticks f q, execute (embedProgram before scanProgram after stop) ticks s=some f ∧
      (embedProgram before scanProgram after stop)[f.pc]?=some stop ∧
      f.pc=before.length+8 ∧ ticks≤4*M+6 ∧ f.indices 1=q ∧ q≤M ∧
      f.registers 0=0 ∧ s.memory (base+q)=0 ∧
      (∀ j : ℕ, j<q → 0<s.memory (base+j)) ∧ f.memory=s.memory ∧
      (∀ i : ℕ, 4 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 2 ≤ r → f.registers r=s.registers r) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨t,f,q,he,hh,hpf,ht,hq,hqM,hzero,hmemzero,hbefore,hmem,hidx,hreal⟩:=
    scanProgram_correct M base initial rfl hb hbits hhole
  have hstart : relocateState before.length initial=s := by
    cases s;simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨t,relocateState before.length f,q,?_,?_,?_,ht,hq,hqM,hzero,hmemzero,hbefore,hmem,hidx,hreal⟩
  · simpa only [hstart] using embedProgram_execute before scanProgram after stop t initial f he
  · exact embedProgram_halt_target before scanProgram after stop f hh
  · simp [relocateState,hpf]

end NLAPhaseFlagScanCaller
