module

public import SpectralRegularisation.Implementation.LocalIterationCandidateDataWork

@[expose] public section

/- Attributed ordinary SSA/metadata bookkeeping for the actual cofactor/vector
   join. No data, cofactor, allocation or trace is supplied by these lemmas. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateCache
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
open NLALocalIterationCandidateProgram NLALocalIterationCandidateData

theorem cache_saved (n r s lambda Q F S z X W B : ℕ) (state : MachineState)
    (h : Inputs n r s lambda Q F S z X W B state) :
    Cache n r s lambda Q F S z X W B (cofactorState state) := by
  constructor <;> simp [cofactorState,saveSetup,run,applyAssignment,value,destination,
    h.n_eq,h.r_eq,h.s_eq,h.lambda_eq,h.Q_eq,h.F_eq,h.S_eq,h.z_eq,h.X_eq,h.W_eq,h.B_eq]

theorem cofactor_inputs (n r s lambda Q F S z X W B : ℕ) (state : MachineState)
    (h : Inputs n r s lambda Q F S z X W B state) :
    NLAFFTClientResolventCofactorPairData.Inputs n r s lambda Q F S z n B (cofactorState state) := by
  constructor <;> simp [cofactorState,saveSetup,run,applyAssignment,value,destination,
    h.n_eq,h.r_eq,h.s_eq,h.lambda_eq,h.Q_eq,h.F_eq,h.S_eq,h.z_eq,h.X_eq,h.W_eq,h.B_eq]

theorem cache_transfer {n r s lambda Q F S z X W B : ℕ} {a b : MachineState}
    (h : Cache n r s lambda Q F S z X W B a)
    (hi : ∀ i : ℕ,113700 ≤ i → b.indices i=a.indices i) :
    Cache n r s lambda Q F S z X W B b :=
  ⟨(hi _ (by decide)).trans h.n_eq,(hi _ (by decide)).trans h.r_eq,
    (hi _ (by decide)).trans h.s_eq,(hi _ (by decide)).trans h.lambda_eq,
    (hi _ (by decide)).trans h.Q_eq,(hi _ (by decide)).trans h.F_eq,
    (hi _ (by decide)).trans h.S_eq,(hi _ (by decide)).trans h.z_eq,
    (hi _ (by decide)).trans h.X_eq,(hi _ (by decide)).trans h.W_eq,
    (hi _ (by decide)).trans h.B_eq,(hi _ (by decide)).trans h.zero_eq⟩

theorem cache_vector {n r s lambda Q F S z X W B : ℕ} {state : MachineState}
    (h : Cache n r s lambda Q F S z X W B state) :
    Cache n r s lambda Q F S z X W B (vectorState state) := by
  constructor <;> simp [vectorState,vectorSetup,run,applyAssignment,value,destination,
    h.n_eq,h.r_eq,h.s_eq,h.lambda_eq,h.Q_eq,h.F_eq,h.S_eq,h.z_eq,h.X_eq,h.W_eq,h.B_eq,h.zero_eq]

theorem vector_inputs (n r s lambda Q F S z X W B : ℕ) (state : MachineState)
    (h : Cache n r s lambda Q F S z X W B state)
    (hR : NLAFFTClientResolventCofactorPairReturn.Returned 32 n r s n S B state) :
    NLAFFTClientStoredCandidateData.Inputs n r s lambda z Q
      (NLAFFTClientResolventCofactorPairGeometry.rightBase 32 n r s n S B)
      (NLAFFTClientResolventCofactorPairGeometry.leftBase 32 n r s n S B)
      B X W (cofactorEnd n r s S B) (vectorState state) := by
  constructor <;> simp [vectorState,vectorSetup,run,applyAssignment,value,destination,cofactorEnd,
    h.n_eq,h.r_eq,h.s_eq,h.lambda_eq,h.Q_eq,h.F_eq,h.S_eq,h.z_eq,h.X_eq,h.W_eq,h.B_eq,h.zero_eq,
    hR.rightBase,hR.leftBase,hR.fullEnd]

theorem vector_pointers (n r s lambda Q F S z X W B : ℕ) (state : MachineState)
    (h : Cache n r s lambda Q F S z X W B state)
    (hR : NLAFFTClientResolventCofactorPairReturn.Returned 32 n r s n S B state) :
    (vectorState state).indices 113711=NLAFFTClientResolventCofactorPairGeometry.rightBase 32 n r s n S B ∧
    (vectorState state).indices 113712=NLAFFTClientResolventCofactorPairGeometry.leftBase 32 n r s n S B ∧
    (vectorState state).indices 113713=B ∧
    (vectorState state).indices 113714=cofactorEnd n r s S B := by
  simp [vectorState,vectorSetup,run,applyAssignment,value,destination,cofactorEnd,
    h.B_eq,h.zero_eq,hR.rightBase,hR.leftBase,hR.fullEnd]

theorem cofactor_memory (state : MachineState) : (cofactorState state).memory=state.memory :=
  run_memory saveSetup {state with pc:=0}

theorem vector_memory (state : MachineState) : (vectorState state).memory=state.memory :=
  run_memory vectorSetup {state with pc:=0}

theorem save_indices (state : MachineState) (i : ℕ) (hi : 58500 ≤ i)
    (ho : i<113700 ∨ 113800 ≤ i) : (run saveSetup state).indices i=state.indices i := by
  apply run_index_outside
  have bounds : ∀a∈saveSetup,destination a<58500 ∨ (113700 ≤ destination a ∧ destination a<113800) := by
    simp [saveSetup,destination]
  intro a ha
  have h:=bounds a ha
  omega

theorem vector_indices (state : MachineState) (i : ℕ) (hi : 58500 ≤ i)
    (ho : i<113700 ∨ 113800 ≤ i) : (run vectorSetup state).indices i=state.indices i := by
  apply run_index_outside
  have bounds : ∀a∈vectorSetup,destination a<58500 ∨ (113700 ≤ destination a ∧ destination a<113800) := by
    simp [vectorSetup,destination]
  intro a ha
  have h:=bounds a ha
  omega

theorem publish_index (state : MachineState) (i : ℕ) (hi : i≠31) :
    (run publish state).indices i=state.indices i := by
  apply run_index_outside
  intro a ha
  simp only [publish,List.mem_singleton] at ha
  subst a
  simpa only [destination] using hi

theorem publish_frontier (n r s lambda Q F S z X W B : ℕ) (state : MachineState)
    (h : Cache n r s lambda Q F S z X W B state)
    (hs : state.indices 17=compactFrontier n r s S B) :
    (run publish state).indices 31=compactFrontier n r s S B := by
  simp [publish,run,applyAssignment,value,destination,h.zero_eq,hs]

end NLALocalIterationCandidateCache
