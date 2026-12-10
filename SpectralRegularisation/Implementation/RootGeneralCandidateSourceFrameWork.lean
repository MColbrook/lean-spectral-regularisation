module

public import SpectralRegularisation.Implementation.RootGeneralCandidateScaledStagesWork

@[expose] public section

/-! The scale setup and division preserve the raw source-address cache. The
division's public frame is applied to the very same halted execution by
determinism. The new frontier is computed from the stored dimensions. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralCandidate
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAResolventTrueVectors
  NLASourceDiagonalisationAccuracy

theorem scale_source_frame {n r s ticks : ℕ} {D : SourceData n r s} {z : Fin n → ℂ}
    {raw a b f : MachineState} {C : Choices D z} (r0 : raw.indices 1=r)
    (h : NormalizedResult n r s raw a D z C) (c : Coefficients C a)
    (eb : execute (NLANaturalIndexCode.program scaleAssignments) 5 {a with pc:=0}=some b)
    (ef : execute NLARootStoredColumnDivision.program ticks {b with pc:=0}=some f)
    (hf : Halted NLARootStoredColumnDivision.program f) :
    (∀ i, 113700 ≤ i → i < 113800 → f.indices i=a.indices i) ∧
    (∀ i, 125200 ≤ i → f.indices i=a.indices i) ∧ a.indices 31 ≤ f.indices 31 := by
  obtain ⟨eqB,_,_⟩:=NLANaturalIndexCode.program_correct scaleAssignments {a with pc:=0} rfl
  have hb : b=run scaleAssignments {a with pc:=0} := Option.some.inj (eb.symm.trans eqB)
  subst b
  let b:=run scaleAssignments {a with pc:=0}
  have bi (i : ℕ) (hi : i < 125000 ∨ 125091 ≤ i) : b.indices i=a.indices i := scale_index _ _ hi
  have b31:=bi 31 (Or.inl (by decide))
  have inp : NLARootStoredColumnDivision.Inputs r n (a.indices 113711) (a.indices 91090) {b with pc:=0} := by
    have hi:=scale_inputs {a with pc:=0}
    change NLARootStoredColumnDivision.Inputs (a.indices 1) (a.indices 0) _ _ b at hi
    rw [h.right_rank.trans r0,h.dimension] at hi
    exact ⟨hi.rows_eq,hi.cols_eq,hi.source_eq,hi.factors_eq⟩
  have hs : a.indices 113711+2*(r*n) ≤ b.indices 31 := by
    rw [b31]
    simpa only [Nat.mul_assoc] using c.right_live
  have hp : ∀ j : Fin n, 0 < b.memory (a.indices 91090+2*j.val) := by
    change ∀ j : Fin n, 0 < (run scaleAssignments {a with pc:=0}).memory (a.indices 91090+2*j.val)
    rw [run_memory]
    exact h.factor_positive
  obtain ⟨u,g,eg,hg,_,_,out⟩:=NLARootStoredColumnDivision.program_correct r n
    (a.indices 113711) (a.indices 91090) {b with pc:=0} rfl inp hs (b31.symm ▸ c.factors_live) hp
  have same:=(execute_halted_trace_unique _ _ _ _ _ _ ef eg hf hg).2
  subst f
  refine ⟨?_,?_,?_⟩
  · intro i h1 h2
    exact (out.indices i (by omega) (Or.inl (by omega)) (Or.inl (by omega))).trans (bi i (Or.inl (by omega)))
  · intro i hi
    exact (out.indices i (by omega) (Or.inr (by omega)) (Or.inr (by omega))).trans (bi i (Or.inr (by omega)))
  · rw [out.frontier]
    change _  ≤  NLARootStoredColumnDivision.endBase r n (b.indices 31)
    rw [b31]
    unfold NLARootStoredColumnDivision.endBase NLARootStoredColumnDivision.outputBase
    omega

end NLARootGeneralCandidate
end
