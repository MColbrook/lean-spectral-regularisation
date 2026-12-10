module

public import SpectralRegularisation.Implementation.RootSeedPhysicalGramProjectionWork

@[expose] public section

/-! Invariant for classical GS projections of an immutable original column.
The family f and nonzero scales describe already computed output words;
they are not a supplied execution trace. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPhysicalGramInnerData
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramProgram
  NLARootSeedPhysicalGramState NLARootSeedPhysicalGramParameters
  NLARootSeedPhysicalGramVector NLARootSeedPhysicalGramMath
  NLAVectorProjectionEuclidean NLARootSeedGramSchmidt

structure Invariant (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : Fin n) (k : ℕ)
    (initial s : MachineState) : Prop
    extends Parameters n source output reference residual frontier s where
  pc : s.pc = address 6
  column : s.indices 92010 = j.val
  counter : s.indices 92011 = k
  uPointer : s.indices 92012 = output+2*n*k
  reference_vector : vector n 1 reference s.memory = f j
  residual_vector : vector n 1 residual s.memory = partialResidual (scaledGram f c) f j k
  columns : ∀ i : Fin n,i.val < j.val → outputColumn n output s.memory i = scaledGram f c i
  memory : ∀ a,a < residual ∨ frontier ≤ a → s.memory a = initial.memory a
  indices : ∀ i,90000 ≤ i → i ≠ 92011 → i ≠ 92012 → s.indices i = initial.indices i
  reals : ∀ i,200 ≤ i → s.registers i = initial.registers i

theorem setup_parameters (n source output reference residual frontier : ℕ) (s : MachineState)
    (h : Parameters n source output reference residual frontier s) :
    Parameters n source output reference residual frontier (innerSetupState s) := by
  apply h.transfer
  intro i hi
  simp [fixedIndices] at hi
  rcases hi with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi <;>
    subst i <;> simp [innerSetupState]

theorem advance_parameters (n source output reference residual frontier : ℕ) (s : MachineState)
    (h : Parameters n source output reference residual frontier s) :
    Parameters n source output reference residual frontier (innerAdvanceState s) := by
  apply h.transfer
  intro i hi
  simp [fixedIndices] at hi
  rcases hi with hi | hi | hi | hi | hi | hi | hi | hi | hi | hi <;>
    subst i <;> simp [innerAdvanceState]

theorem setup_invariant (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : Fin n)
    (initial : MachineState) (h : Parameters n source output reference residual frontier initial)
    (hJ : initial.indices 92010 = j.val)
    (hr : vector n 1 reference initial.memory = f j)
    (hv : vector n 1 residual initial.memory = f j)
    (hu : ∀ i : Fin n,i.val < j.val → outputColumn n output initial.memory i = scaledGram f c i) :
    Invariant n source output reference residual frontier f c j 0 initial
      (callResult 5 6 (innerSetupState initial)) := by
  refine ⟨(setup_parameters _ _ _ _ _ _ _ h).call_transfer 5 6,rfl,?_,?_,?_,hr,?_,hu,?_,?_,?_⟩
  · simpa [callResult,NLAToomDFSController.jumpState,relocateState,innerSetupState] using hJ
  · simp [callResult,NLAToomDFSController.jumpState,relocateState,innerSetupState]
  · simp [callResult,NLAToomDFSController.jumpState,relocateState,innerSetupState,h.outputWord,h.zero]
  · change vector n 1 residual initial.memory = partialResidual (scaledGram f c) f j 0
    simpa only [partialResidual_zero] using hv
  · intro a ha; rfl
  · intro i hi hi' hi''
    change (innerSetupState initial).indices i = initial.indices i
    simp [innerSetupState,hi',hi'']
  · intro i hi; rfl

theorem after_projection_invariant (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j : Fin n) (k : ℕ)
    (initial s projected : MachineState)
    (h : Invariant n source output reference residual frontier f c j k initial s)
    (hk : k < j.val)
    (hp : NLAVectorProjectionRoot.Result n (output+2*n*k) reference residual
      (projectionSetupState s) projected) :
    Invariant n source output reference residual frontier f c j (k+1) initial
      (callResult 9 6 (innerAdvanceState projected)) := by
  let i : Fin n := ⟨k,lt_trans hk j.is_lt⟩
  have hs := NLARootSeedPhysicalGramProjection.setup_parameters _ _ _ _ _ _ s h.toParameters
  have hpp := NLARootSeedPhysicalGramProjection.projection_parameters _ _ _ _ _ _ k
    (projectionSetupState s) projected hs hp
  have hRe := NLARootSeedPhysicalGramProjection.projection_reference _ _ _ _ _
    (projectionSetupState s) projected hp
  have hRes := NLARootSeedPhysicalGramProjection.projection_residual n source output reference residual frontier
    f c j i (projectionSetupState s) projected hp (h.columns i hk) h.reference_vector h.residual_vector
  have hCols := NLARootSeedPhysicalGramProjection.projection_columns _ _ _ _ _ _ k
    (projectionSetupState s) projected hs hp
  have hCounter : projected.indices 92011 = k := by
    rw [hp.indices 92011 (by decide)]
    simpa [projectionSetupState] using h.counter
  have hPointer : projected.indices 92012 = output+2*n*k := by
    rw [hp.indices 92012 (by decide)]
    simpa [projectionSetupState] using h.uPointer
  refine ⟨(advance_parameters _ _ _ _ _ _ projected hpp).call_transfer 9 6,rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (innerAdvanceState projected).indices 92010 = j.val
    simp only [innerAdvanceState,Function.update_of_ne (by decide : 92010 ≠ 92012),
      Function.update_of_ne (by decide : 92010 ≠ 92011)]
    rw [hp.indices 92010 (by decide)]
    simpa [projectionSetupState] using h.column
  · change (innerAdvanceState projected).indices 92011 = k+1
    simp [innerAdvanceState,hCounter,hpp.one]
  · change (innerAdvanceState projected).indices 92012 = output+2*n*(k+1)
    simp [innerAdvanceState,hPointer,hpp.stride]
    ring
  · exact hRe.trans h.reference_vector
  · exact hRes
  · intro a ha
    exact (hCols a).trans (h.columns a ha)
  · intro a ha
    change projected.memory a = initial.memory a
    have he := hp.memory a (ha.imp_right (fun hb => by rw [←hpp.frontier_eq];exact hb))
    exact he.trans (h.memory a ha)
  · intro a ha ha' ha''
    change (innerAdvanceState projected).indices a = initial.indices a
    rw [show (innerAdvanceState projected).indices a = projected.indices a by
      simp [innerAdvanceState,ha',ha'']]
    rw [hp.indices a ha]
    have hs' : (projectionSetupState s).indices a = s.indices a := by
      have h0 : a ≠ 86000 := by omega
      have h1 : a ≠ 86001 := by omega
      have h2 : a ≠ 86002 := by omega
      have h3 : a ≠ 86003 := by omega
      simp [projectionSetupState,h0,h1,h2,h3]
    exact hs'.trans (h.indices a ha ha' ha'')
  · intro a ha
    change projected.registers a = initial.registers a
    exact (hp.reals a ha).trans (h.reals a ha)

end NLARootSeedPhysicalGramInnerData
end
