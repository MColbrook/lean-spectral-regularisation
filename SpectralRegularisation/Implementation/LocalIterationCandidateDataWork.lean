module

public import SpectralRegularisation.Implementation.LocalIterationCandidateProgramWork

@[expose] public section

/- Raw stored arrays only. All cofactor and vector executions are conclusions
   of the pending whole join, never supplied assumptions. The scratch address
   is explicitly a reusable live frontier, not an upper bound on past writes. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateData
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
open NLALocalIterationCandidateProgram
variable {q R : ℕ}

structure Inputs (n r s lambda Q F S z X W B : ℕ) (state : MachineState) : Prop where
  n_eq : state.indices 0=n
  r_eq : state.indices 1=r
  s_eq : state.indices 2=s
  lambda_eq : state.indices 15=lambda
  Q_eq : state.indices 16=Q
  F_eq : state.indices 17=F
  S_eq : state.indices 18=S
  z_eq : state.indices 19=z
  X_eq : state.indices 20=X
  W_eq : state.indices 21=W
  B_eq : state.indices 31=B

structure Cache (n r s lambda Q F S z X W B : ℕ) (state : MachineState) : Prop where
  n_eq : state.indices 113700=n
  r_eq : state.indices 113701=r
  s_eq : state.indices 113702=s
  lambda_eq : state.indices 113703=lambda
  Q_eq : state.indices 113704=Q
  F_eq : state.indices 113705=F
  S_eq : state.indices 113706=S
  z_eq : state.indices 113707=z
  X_eq : state.indices 113708=X
  W_eq : state.indices 113709=W
  B_eq : state.indices 113710=B
  zero_eq : state.indices 113799=0

def cofactorState (state : MachineState) : MachineState :=
  {run saveSetup {state with pc:=0} with pc:=0}

def vectorState (state : MachineState) : MachineState :=
  {run vectorSetup {state with pc:=0} with pc:=0}

structure Result (scheme : NLAFixedRankMatrix.Scheme q R)
    (n r s lambda Q F S z X W B : ℕ) (initial final : MachineState) : Prop where
  dimension : final.indices 0=n
  right_rank : final.indices 1=r
  left_rank : final.indices 2=s
  right_pointer : final.indices 15=NLAFFTClientStoredCandidateGeometry.rightOutput
    n r s (cofactorEnd n r s S B)
  left_pointer : final.indices 16=NLAFFTClientStoredCandidateGeometry.leftOutput
    n r s (cofactorEnd n r s S B)
  frontier : final.indices 31=compactFrontier n r s S B
  right_cofactor_pointer : final.indices 113711=
    NLAFFTClientResolventCofactorPairGeometry.rightBase 32 n r s n S B
  left_cofactor_pointer : final.indices 113712=
    NLAFFTClientResolventCofactorPairGeometry.leftBase 32 n r s n S B
  adjoint_pointer : final.indices 113713=B
  vector_input_frontier : final.indices 113714=cofactorEnd n r s S B
  cached : Cache n r s lambda Q F S z X W B final
  right_live : final.indices 15+2*n*n ≤ final.indices 31
  left_live : final.indices 16+2*n*n ≤ final.indices 31
  memory_prefix : ∀ x : ℕ,x<B → final.memory x=initial.memory x
  indices : ∀ i : ℕ,58500 ≤ i → (i<113700 ∨ 113800 ≤ i) → final.indices i=initial.indices i
  reals : ∀ i : ℕ,41 ≤ i → final.registers i=initial.registers i
  stages : ∃(cofactorTicks : ℕ) (cofactors : MachineState),
    NLAFFTClientResolventCofactorPairRoot.Output 32 n r s lambda Q F S z n B
      cofactorTicks (cofactorState initial) cofactors ∧
    ∃(vectorTicks : ℕ) (vectors : MachineState),
      NLAFFTClientStoredCandidateRootData.Output 32 scheme n r s lambda z Q
        (NLAFFTClientResolventCofactorPairGeometry.rightBase 32 n r s n S B)
        (NLAFFTClientResolventCofactorPairGeometry.leftBase 32 n r s n S B)
        B X W (cofactorEnd n r s S B) vectorTicks (vectorState cofactors) vectors ∧
      final.memory=vectors.memory ∧
      (∀ x : ℕ,x<cofactorEnd n r s S B → final.memory x=cofactors.memory x)

end NLALocalIterationCandidateData
