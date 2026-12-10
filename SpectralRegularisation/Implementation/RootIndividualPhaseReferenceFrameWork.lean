module

public import SpectralRegularisation.Implementation.RootIndividualPhaseCoordinatesWork

@[expose] public section

/-! Carry the original reference matrices and eigenvalue array through
the penalty, pencil and phase steps using only the certified memory prefix. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLAIndividualMatrixVector NLARootLiteralFirstSelection

theorem ref_frame {n : ℕ} {δ : ℝ} {A : CMatrix n} {p : Parameters} {a b : MachineState}
    (ref : Reference n A δ p a)
    (inds : ∀ k,k∈[120002,120003,120004] → b.indices k=a.indices k)
    (mem : ∀ i,i < a.indices 31 → b.memory i=a.memory i) :
    matrix n b 120002=matrix n a 120002 ∧ matrix n b 120003=matrix n a 120003 ∧ nodes n b=nodes n a := by
  refine ⟨matrix_prefix _ _ _ _ (inds _ (by decide)) ref.x_span mem,
    matrix_prefix _ _ _ _ (inds _ (by decide)) ref.w_span mem,?_⟩
  change readVector n b.memory (b.indices 120004)=readVector n a.memory (a.indices 120004)
  rw [inds _ (by decide)]
  exact NLAIndividualAllocatedDirectionsState.vector_prefix _ _ _ _ _ ref.nodes_span mem

theorem phase_reference {be : UniformBackend} {p : Parameters} {ticks arena Ab A j : ℕ}
    {A0 : CMatrix p.n} {δ : ℝ} {seed : Program} {sel dirs pi ini a : MachineState} {z : ℂ}
    (h : NLARootFirstIndividualPhase.Result be p.n A0 δ seed p sel dirs pi ini a ticks arena Ab A j z) :
    matrix p.n a 120002=matrix p.n dirs 120002 ∧ matrix p.n a 120003=matrix p.n dirs 120003 ∧
      nodes p.n a=nodes p.n dirs := by
  let hp:=h.prior
  let e:=hp.prior
  obtain ⟨x,w,l⟩:=ref_frame e.direction.reference (b:=pi) (by
    intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl <;> exact e.high_indices _ (by decide) (Or.inr (by decide)) (Or.inl (by decide)))
    (fun i hi=>e.memory i (Or.inl hi))
  obtain ⟨x',w',l'⟩:=ref_frame e.reference (b:=ini) (by
    intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl <;> exact hp.indices _ (by decide) (Or.inr (by decide)) (Or.inl (by decide)))
    (fun i hi=>hp.memory i (Or.inl hi))
  obtain ⟨x'',w'',l''⟩:=ref_frame hp.reference (b:=a) (by
    intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl <;> exact h.indices _ (by decide) (Or.inl (by decide)))
    (fun i hi=>h.memory i (Or.inl hi))
  exact ⟨x''.trans (x'.trans x),w''.trans (w'.trans w),l''.trans (l'.trans l)⟩

end NLARootIndividualReference
end
