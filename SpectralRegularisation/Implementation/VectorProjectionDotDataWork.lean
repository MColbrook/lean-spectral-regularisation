module

public import SpectralRegularisation.Implementation.VectorProjectionMathWork
public import SpectralRegularisation.Implementation.VectorProjectionProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorProjectionDotData
open DeterministicSpectralRegularisation
open NLAVectorProjectionMath NLAVectorProjectionProgram
open NLAVectorSquaredSumProgram NLAVectorSquaredSumData

structure Inputs (count u reference residual : ℕ) (s : MachineState) : Prop where
  count_eq : s.indices 86000=count
  u_eq : s.indices 86001=u
  reference_eq : s.indices 86002=reference
  residual_eq : s.indices 86003=residual

structure Invariant (count u reference residual j : ℕ) (initial state : MachineState) : Prop
    extends Inputs count u reference residual state where
  pc : state.pc=9
  counter : state.indices 86100=j
  one : state.indices 86105=1
  zeroNat : state.indices 86104=0
  zeroReal : state.registers 104=0
  uPointer : state.indices 86101=u+2*j
  referencePointer : state.indices 86102=reference+2*j
  realPart : state.registers 90=(dot j u reference initial.memory).re
  imagPart : state.registers 91=(dot j u reference initial.memory).im
  norm : state.registers 92=value j 1 u initial.memory
  memory : state.memory=initial.memory
  indices : ∀ k,k<86100 ∨ 86106 ≤ k → state.indices k=initial.indices k
  reals : ∀ k,k<90 ∨ 105 ≤ k → state.registers k=initial.registers k

theorem setup_invariant (count u reference residual : ℕ) (initial : MachineState)
    (h : Inputs count u reference residual initial) :
    Invariant count u reference residual 0 initial (dotSetupState initial) := by
  refine {
    count_eq := ?_
    u_eq := ?_
    reference_eq := ?_
    residual_eq := ?_
    pc := rfl
    counter := ?_
    one := ?_
    zeroNat := ?_
    zeroReal := ?_
    uPointer := ?_
    referencePointer := ?_
    realPart := ?_
    imagPart := ?_
    norm := ?_
    memory := rfl
    indices := ?_
    reals := ?_
  }
  · simpa [dotSetupState] using h.count_eq
  · simpa [dotSetupState] using h.u_eq
  · simpa [dotSetupState] using h.reference_eq
  · simpa [dotSetupState] using h.residual_eq
  · simp [dotSetupState]
  · simp [dotSetupState]
  · simp [dotSetupState]
  · simp [dotSetupState]
  · simpa [dotSetupState] using h.u_eq
  · simpa [dotSetupState] using h.reference_eq
  · simp [dotSetupState,dot_zero]
  · simp [dotSetupState,dot_zero]
  · simp [dotSetupState,value_zero]
  · intro k hk
    simp [dotSetupState,show k≠86104 by omega,show k≠86105 by omega,
      show k≠86100 by omega,show k≠86101 by omega,show k≠86102 by omega]
  · intro k hk
    simp [dotSetupState,show k≠90 by omega,show k≠91 by omega,
      show k≠92 by omega,show k≠104 by omega]

theorem round_invariant (count u reference residual j : ℕ) (initial state : MachineState)
    (h : Invariant count u reference residual j initial state) :
    Invariant count u reference residual (j+1) initial (dotRoundState state) := by
  refine {
    count_eq := ?_
    u_eq := ?_
    reference_eq := ?_
    residual_eq := ?_
    pc := rfl
    counter := ?_
    one := ?_
    zeroNat := ?_
    zeroReal := ?_
    uPointer := ?_
    referencePointer := ?_
    realPart := ?_
    imagPart := ?_
    norm := ?_
    memory := h.memory
    indices := ?_
    reals := ?_
  }
  · simpa [dotRoundState] using h.count_eq
  · simpa [dotRoundState] using h.u_eq
  · simpa [dotRoundState] using h.reference_eq
  · simpa [dotRoundState] using h.residual_eq
  · simp [dotRoundState,h.counter]
  · simpa [dotRoundState] using h.one
  · simpa [dotRoundState] using h.zeroNat
  · simpa [dotRoundState] using h.zeroReal
  · simp [dotRoundState,h.uPointer,Nat.mul_add,Nat.add_assoc]
  · simp [dotRoundState,h.referencePointer,Nat.mul_add,Nat.add_assoc]
  · simpa [dotRoundState,h.memory,h.uPointer,h.referencePointer,h.realPart] using
      (dot_components j u reference initial.memory).1.symm
  · simpa [dotRoundState,h.memory,h.uPointer,h.referencePointer,h.imagPart] using
      (dot_components j u reference initial.memory).2.symm
  · simpa [dotRoundState,h.memory,h.uPointer,h.norm,pow_two] using
      (value_succ j 1 u initial.memory).symm
  · intro k hk
    simpa [dotRoundState,show k≠86100 by omega,show k≠86101 by omega,
      show k≠86102 by omega] using h.indices k hk
  · intro k hk
    simpa [dotRoundState,show k≠90 by omega,show k≠91 by omega,
      show k≠92 by omega,show k≠93 by omega,show k≠94 by omega,
      show k≠95 by omega,show k≠96 by omega,show k≠97 by omega,
      show k≠98 by omega] using h.reals k hk

structure Result (count u reference residual : ℕ) (initial final : MachineState) : Prop
    extends Inputs count u reference residual final where
  realPart : final.registers 90=(dot count u reference initial.memory).re
  imagPart : final.registers 91=(dot count u reference initial.memory).im
  norm : final.registers 92=value count 1 u initial.memory
  one : final.indices 86105=1
  zeroNat : final.indices 86104=0
  zeroReal : final.registers 104=0
  memory : final.memory=initial.memory
  indices : ∀ k,k<86100 ∨ 86106 ≤ k → final.indices k=initial.indices k
  reals : ∀ k,k<90 ∨ 105 ≤ k → final.registers k=initial.registers k

end NLAVectorProjectionDotData
end
