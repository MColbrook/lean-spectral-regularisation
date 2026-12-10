module

public import SpectralRegularisation.Implementation.VectorProjectionDotDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorProjectionAxpyData
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAVectorProjectionMath NLAVectorProjectionProgram NLAVectorProjectionDotData
open NLAVectorSquaredSumProgram

structure Invariant (count u reference residual j : ℕ) (initial state : MachineState) : Prop
    extends Inputs count u reference residual state where
  pc : state.pc=40
  counter : state.indices 86100=j
  one : state.indices 86105=1
  zeroNat : state.indices 86104=0
  uPointer : state.indices 86101=u+2*j
  residualPointer : state.indices 86103=residual+2*j
  realPart : state.registers 90=(coefficient count u reference initial.memory).re
  imagPart : state.registers 91=(coefficient count u reference initial.memory).im
  norm : state.registers 92=value count 1 u initial.memory
  memory : state.memory=memoryBlockWrite initial.memory residual (2*j)
    (outputWord u residual initial.memory (coefficient count u reference initial.memory))
  indices : ∀ k,k<86100 ∨ 86106 ≤ k → state.indices k=initial.indices k
  reals : ∀ k,k<90 ∨ 105 ≤ k → state.registers k=initial.registers k

theorem setup_invariant (count u reference residual : ℕ) (initial state : MachineState)
    (h : NLAVectorProjectionDotData.Result count u reference residual initial state) :
    Invariant count u reference residual 0 initial (axpySetupState (quotientState state)) := by
  have hc := divide_real_components (dot count u reference initial.memory) (value count 1 u initial.memory)
  refine {
    count_eq := ?_
    u_eq := ?_
    reference_eq := ?_
    residual_eq := ?_
    pc := rfl
    counter := ?_
    one := ?_
    zeroNat := ?_
    uPointer := ?_
    residualPointer := ?_
    realPart := ?_
    imagPart := ?_
    norm := ?_
    memory := ?_
    indices := ?_
    reals := ?_
  }
  · simpa [axpySetupState,quotientState] using h.count_eq
  · simpa [axpySetupState,quotientState] using h.u_eq
  · simpa [axpySetupState,quotientState] using h.reference_eq
  · simpa [axpySetupState,quotientState] using h.residual_eq
  · simp [axpySetupState]
  · simpa [axpySetupState,quotientState] using h.one
  · simpa [axpySetupState,quotientState] using h.zeroNat
  · simpa [axpySetupState,quotientState] using h.u_eq
  · simpa [axpySetupState,quotientState] using h.residual_eq
  · simp [axpySetupState,quotientState,h.realPart,h.norm,coefficient,hc.1]
  · simp [axpySetupState,quotientState,h.imagPart,h.norm,coefficient,hc.2]
  · simpa [axpySetupState,quotientState] using h.norm
  · simpa [axpySetupState,quotientState,memoryBlockWrite_zero] using h.memory
  · intro k hk
    simpa [axpySetupState,quotientState,show k≠86100 by omega,
      show k≠86101 by omega,show k≠86103 by omega] using h.indices k hk
  · intro k hk
    simpa [axpySetupState,quotientState,show k≠90 by omega,show k≠91 by omega]
      using h.reals k hk

theorem read_u (count u reference residual j : ℕ) (initial state : MachineState)
    (h : Invariant count u reference residual j initial state) (hj : j<count)
    (hSeparate : u+2*count ≤ residual ∨ residual+2*count ≤ u) :
    state.memory (state.indices 86101)=initial.memory (u+2*j) ∧
    state.memory (state.indices 86101+1)=initial.memory (u+2*j+1) := by
  rw [h.memory,h.uPointer]
  constructor
  · apply memoryBlockWrite_outside
    rcases hSeparate with hs|hs <;> omega
  · apply memoryBlockWrite_outside
    rcases hSeparate with hs|hs <;> omega

theorem read_residual (count u reference residual j : ℕ) (initial state : MachineState)
    (h : Invariant count u reference residual j initial state) :
    state.memory (state.indices 86103)=initial.memory (residual+2*j) ∧
    state.memory (state.indices 86103+1)=initial.memory (residual+2*j+1) := by
  rw [h.memory,h.residualPointer]
  constructor <;> apply memoryBlockWrite_outside <;> omega

theorem round_memory (count u reference residual j : ℕ) (initial state : MachineState)
    (h : Invariant count u reference residual j initial state) (hj : j<count)
    (hSeparate : u+2*count ≤ residual ∨ residual+2*count ≤ u) :
    (axpyRoundState state).memory=memoryBlockWrite initial.memory residual (2*(j+1))
      (outputWord u residual initial.memory (coefficient count u reference initial.memory)) := by
  obtain ⟨hur,hui⟩ := read_u count u reference residual j initial state h hj hSeparate
  obtain ⟨hvr,hvi⟩ := read_residual count u reference residual j initial state h
  have ho := output_components u residual initial.memory
    (coefficient count u reference initial.memory) j
  change Function.update (Function.update state.memory (state.indices 86103)
    (state.memory (state.indices 86103) -
      (state.registers 90*state.memory (state.indices 86101) -
       state.registers 91*state.memory (state.indices 86101+1))))
    (state.indices 86103+1)
    (state.memory (state.indices 86103+1) -
      (state.registers 90*state.memory (state.indices 86101+1) +
       state.registers 91*state.memory (state.indices 86101))) = _
  rw [hur,hui,hvr,hvi,h.realPart,h.imagPart,h.memory,h.residualPointer,
    NLAComplexPolynomialScale.scaleMemory_pair,ho.1,ho.2]

theorem round_invariant (count u reference residual j : ℕ) (initial state : MachineState)
    (h : Invariant count u reference residual j initial state) (hj : j<count)
    (hSeparate : u+2*count ≤ residual ∨ residual+2*count ≤ u) :
    Invariant count u reference residual (j+1) initial (axpyRoundState state) := by
  refine {
    count_eq := ?_
    u_eq := ?_
    reference_eq := ?_
    residual_eq := ?_
    pc := rfl
    counter := ?_
    one := ?_
    zeroNat := ?_
    uPointer := ?_
    residualPointer := ?_
    realPart := ?_
    imagPart := ?_
    norm := ?_
    memory := round_memory count u reference residual j initial state h hj hSeparate
    indices := ?_
    reals := ?_
  }
  · simpa [axpyRoundState] using h.count_eq
  · simpa [axpyRoundState] using h.u_eq
  · simpa [axpyRoundState] using h.reference_eq
  · simpa [axpyRoundState] using h.residual_eq
  · simp [axpyRoundState,h.counter]
  · simpa [axpyRoundState] using h.one
  · simpa [axpyRoundState] using h.zeroNat
  · simp [axpyRoundState,h.uPointer,Nat.mul_add,Nat.add_assoc]
  · simp [axpyRoundState,h.residualPointer,Nat.mul_add,Nat.add_assoc]
  · simpa [axpyRoundState] using h.realPart
  · simpa [axpyRoundState] using h.imagPart
  · simpa [axpyRoundState] using h.norm
  · intro k hk
    simpa [axpyRoundState,show k≠86100 by omega,show k≠86101 by omega,
      show k≠86103 by omega] using h.indices k hk
  · intro k hk
    simpa [axpyRoundState,show k≠93 by omega,show k≠94 by omega,
      show k≠95 by omega,show k≠96 by omega,show k≠97 by omega,show k≠98 by omega]
      using h.reals k hk

end NLAVectorProjectionAxpyData
end
