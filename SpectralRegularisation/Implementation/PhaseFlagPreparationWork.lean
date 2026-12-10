module

public import SpectralRegularisation.Implementation.PhaseFlagProgramWork
public import SpectralRegularisation.Implementation.PhaseFlagInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseFlagPreparation
open DeterministicSpectralRegularisation NLAPhaseFlagProgram
open NLAPhaseFlagInitialization NLAPhaseExclusionFlags NLAPhaseFlagInvariant

theorem init_call (M base : ℕ) (s : MachineState) (hp : s.pc=2)
    (hM : s.indices 37000=M) (hb : s.indices 37021=base) :
    ∃ ticks f, execute phaseProgram ticks s=some f ∧ f.pc=15 ∧ ticks≤4*M+14 ∧
      FlagWords M base ∅ f.memory ∧
      (∀ z : ℕ, z<base ∨ base+(M+1)≤z → f.memory z=s.memory z) ∧
      (∀ i : ℕ, 4 ≤ i → i≠16 → i≠37024 → i≠37025 → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 1 ≤ r → f.registers r=s.registers r) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨t,f,he,hh,hpf,ht,hwords,hmem,hidx,hreal⟩:=initProgram_correct M base initial rfl hM hb
  have hstart : relocateState loopPrefix.length initial=s := by
    cases s;simp_all only [initial,relocateState,prefix_length,Nat.add_zero]
  have hc:=embedProgram_execute loopPrefix initProgram afterInit initReturn t initial f he
  rw [hstart,←as_init_embed] at hc
  have hs:=embedProgram_halt_target loopPrefix initProgram afterInit initReturn f hh
  rw [←as_init_embed] at hs
  refine ⟨t+1,{relocateState loopPrefix.length f with pc:=15},?_,rfl,by omega,hwords,hmem,hidx,hreal⟩
  rw [execute_add,hc,Option.bind_some]
  simp [execute,step,hs,initReturn]

theorem prepare_correct (M count source base : ℕ) (D : ℝ) (a b : ℕ → ℂ)
    (s : MachineState) (hp : s.pc=0) (hM : s.indices 37000=M)
    (hc : s.indices 37023=count) (hs : s.indices 37020=source) (hb : s.indices 37021=base)
    (hD : s.registers 31=D) :
    ∃ ticks f, execute phaseProgram ticks s=some f ∧ f.pc=15 ∧ ticks≤4*M+16 ∧
      f.indices 37022=0 ∧ Invariant s M count source base D a b 0 f := by
  let u:=startState s
  have uM : u.indices 37000=M := by simpa [u,startState] using hM
  have uB : u.indices 37021=base := by simpa [u,startState] using hb
  obtain ⟨t,f,he,hpf,ht,hwords,hmem,hi,hr⟩:=init_call M base u rfl uM uB
  have hf : Persistent s M count source base D f := by
    constructor
    · exact (hi 37000 (by omega) (by decide) (by decide) (by decide)).trans uM
    · have hu : u.indices 37020=source := by simpa [u,startState] using hs
      exact (hi 37020 (by omega) (by decide) (by decide) (by decide)).trans hu
    · exact (hi 37021 (by omega) (by decide) (by decide) (by decide)).trans uB
    · have hu : u.indices 37023=count := by simpa [u,startState] using hc
      exact (hi 37023 (by omega) (by decide) (by decide) (by decide)).trans hu
    · have hu : u.indices 37026=1 := by simp [u,startState]
      exact (hi 37026 (by omega) (by decide) (by decide) (by decide)).trans hu
    · exact (hr 31 (by omega)).trans hD
    · intro i hn
      rw [hi i (by omega) (by omega) (by omega) (by omega)]
      simp [u,startState,Function.update_of_ne (by omega : i≠37022),Function.update_of_ne (by omega : i≠37026)]
    · intro r hn
      exact hr r (by omega)
  refine ⟨2+t,f,?_,hpf,by omega,?_,hf,hmem,∅,by simp,hwords,?_⟩
  · rw [execute_add,prefix_execute s hp,Option.bind_some];exact he
  · rw [hi 37022 (by omega) (by decide) (by decide) (by decide)]
    simp [u,startState]
  · intro i hn
    omega

end NLAPhaseFlagPreparation
