module

public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsGeometryWork
public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsWordFramesWork
public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsCacheWork

@[expose] public section

/-! The finite invariant derives the norms and ordinary pairing of the
original raw X/Y words. Previously completed labels and the transpose
survive each row. Every norm identity is an exact finite-sum identity. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateStatisticsPrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLALocalIterationCandidateStatisticsProgram NLALocalIterationCandidateStatisticsData
open NLALocalIterationCandidateStatistics NLALocalIterationCandidateStatisticsGeometry
open NLALocalIterationCandidateStatisticsWordFrames
open scoped BigOperators

theorem square_entry_before (n base i k : ℕ) (hi : i<n) (hk : k<n) :
    base+2*(n*i+k)+2 ≤ base+2*(n*n) := by
  have h:=Nat.mul_le_mul_left n (Nat.succ_le_of_lt hi)
  nlinarith only [h,hk]

theorem row_low {n Xt Y alpha beta pair e : ℕ} {before after : MachineState}
    (h : RowResult n Xt Y alpha beta pair e before after)
    (hAB : alpha ≤ beta) (hBP : beta ≤ pair) (a : ℕ) (ha : a<alpha) :
    after.memory a=before.memory a := h.memory a (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))

theorem other_tables {n Xt Y alpha beta pair e : ℕ} {before after : MachineState}
    (h : RowResult n Xt Y alpha beta pair e before after)
    (hAB : alpha+2*n ≤ beta) (hBP : beta+2*n ≤ pair)
    (i : ℕ) (hi : i<n) (he : e<n) (hie : i≠e) :
    readComplex after.memory alpha i=readComplex before.memory alpha i ∧
    readComplex after.memory beta i=readComplex before.memory beta i ∧
    readComplex after.memory pair i=readComplex before.memory pair i := by
  refine ⟨?_,?_,?_⟩ <;> apply Complex.ext
  all_goals
    change after.memory _=before.memory _
    apply h.memory <;> omega

theorem row_norm_meanings {initial before : MachineState} {e : ℕ}
    (h : Prefix initial e before) (he : e < initial.indices 0)
    (hY : initial.indices 16+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    NLAVectorSquaredSumProgram.value (initial.indices 0) 1
        (transposeBase (initial.indices 0) (initial.indices 31)+2*initial.indices 0*e) before.memory=
      columnSquare initial ⟨e,he⟩ ∧
    NLAVectorSquaredSumProgram.value (initial.indices 0) 1 (initial.indices 16+2*initial.indices 0*e) before.memory=
      rowSquare initial ⟨e,he⟩ := by
  constructor
  · rw [value_complex]
    unfold columnSquare
    apply Finset.sum_congr rfl
    intro k _
    rw [complex_row]
    exact congrArg Complex.normSq (h.transpose ⟨e,he⟩ k)
  · rw [value_complex]
    unfold rowSquare
    apply Finset.sum_congr rfl
    intro k _
    rw [complex_row]
    apply congrArg Complex.normSq
    apply complex_prefix initial.memory before.memory (initial.indices 31)
      (initial.indices 16) (initial.indices 0*e+k.val) (fun a ha=>h.memory a (Or.inl ha))
    exact (square_entry_before _ _ _ _ he k.isLt).trans hY

theorem row_pairing_meaning {initial before : MachineState} {e : ℕ}
    (h : Prefix initial e before) (he : e < initial.indices 0)
    (hY : initial.indices 16+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    (∑ k∈Finset.range (initial.indices 0),
      readComplex before.memory (initial.indices 16) (initial.indices 0*e+k)*
      readComplex before.memory (transposeBase (initial.indices 0) (initial.indices 31)) (initial.indices 0*e+k))=
      pairing initial ⟨e,he⟩ := by
  unfold pairing
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ=>
    readComplex initial.memory (initial.indices 16) (initial.indices 0*e+k)*
    readComplex initial.memory (initial.indices 15) (initial.indices 0*k+e))]
  apply Finset.sum_congr rfl
  intro k hk
  have hk:=Finset.mem_range.mp hk
  have hT:=h.transpose ⟨e,he⟩ ⟨k,hk⟩
  have hRead:=complex_prefix initial.memory before.memory (initial.indices 31)
    (initial.indices 16) (initial.indices 0*e+k) (fun a ha=>h.memory a (Or.inl ha))
    ((square_entry_before _ _ _ _ he hk).trans hY)
  rw [hT,hRead]

theorem prefix_after_row {initial before after : MachineState} {e : ℕ}
    (h : Prefix initial e before) (he : e < initial.indices 0)
    (hY : initial.indices 16+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31)
    (hr : RowResult (initial.indices 0) (transposeBase (initial.indices 0) (initial.indices 31))
      (initial.indices 16) (alphaBase (initial.indices 0) (initial.indices 31))
      (betaBase (initial.indices 0) (initial.indices 31))
      (pairingBase (initial.indices 0) (initial.indices 31)) e before after) : Prefix initial (e+1) after := by
  let n:=initial.indices 0
  let B:=initial.indices 31
  let alpha:=alphaBase n B
  let beta:=betaBase n B
  let pair:=pairingBase n B
  change RowResult n (transposeBase n B) (initial.indices 16) alpha beta pair e before after at hr
  change e<n at he
  have hAB : alpha+2*n ≤ beta:=by rfl
  have hBP : beta+2*n ≤ pair:=by rfl
  have hOrder:=array_order n B
  obtain ⟨hAlpha,hBeta⟩:=row_norm_meanings h he hY
  have hPair:=row_pairing_meaning h he hY
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    by_cases hie : i.val=e
    · have hFin : i=⟨e,he⟩:=Fin.ext hie
      subst i
      exact hr.alpha.trans (congrArg (fun x : ℝ=>(x:ℂ)) hAlpha)
    · exact ((other_tables hr hAB hBP i.val i.isLt he hie).1).trans (h.alpha i (by omega))
  · intro i hi
    by_cases hie : i.val=e
    · have hFin : i=⟨e,he⟩:=Fin.ext hie
      subst i
      exact hr.beta.trans (congrArg (fun x : ℝ=>(x:ℂ)) hBeta)
    · exact ((other_tables hr hAB hBP i.val i.isLt he hie).2.1).trans (h.beta i (by omega))
  · intro i hi
    by_cases hie : i.val=e
    · have hFin : i=⟨e,he⟩:=Fin.ext hie
      subst i
      exact hr.pairing.trans hPair
    · exact ((other_tables hr hAB hBP i.val i.isLt he hie).2.2).trans (h.pairing i (by omega))
  · intro i j
    apply Eq.trans (complex_prefix before.memory after.memory alpha (transposeBase n B)
      (n*i.val+j.val) (row_low hr hOrder.2.2.1 hOrder.2.2.2.1) ?_) (h.transpose i j)
    exact square_entry_before n (transposeBase n B) i.val j.val i.isLt j.isLt
  · intro a ha
    change a<B ∨ finalEnd n B ≤ a at ha
    have hBounds:=row_output_order n B e he
    apply Eq.trans (hr.memory a ?_ ?_ ?_) (h.memory a ha)
    all_goals
      rcases ha with ha|ha
      · exact Or.inl (by omega)
      · right
        omega
  · intro i hi hs hp
    exact (hr.indices i hi hs hp).trans (h.indices i hi hs hp)
  · intro i hi
    exact (hr.registers i hi).trans (h.registers i hi)

theorem prefix_pc {initial t : MachineState} {e : ℕ} (h : Prefix initial e t) (pc : ℕ) :
    Prefix initial e {t with pc:=pc} := by exact {h with}

theorem prefix_advance {initial t : MachineState} {e : ℕ} (h : Prefix initial e t) :
    Prefix initial e (prepared 4 2 advanceAssignments t) := by
  have hm:=prepared_memory 4 2 advanceAssignments t
  have hb:=prepared_registers 4 2 advanceAssignments t
  constructor
  · intro j hj
    rw [hm]
    exact h.alpha j hj
  · intro j hj
    rw [hm]
    exact h.beta j hj
  · intro j hj
    rw [hm]
    exact h.pairing j hj
  · intro i j
    rw [hm]
    exact h.transpose i j
  · intro a ha
    exact (congrFun hm a).trans (h.memory a ha)
  · intro i hi hs hp
    have hf : (prepared 4 2 advanceAssignments t).indices i=t.indices i := by
      apply prepared_index
      simp [advanceAssignments,destination]
      omega
    exact hf.trans (h.indices i hi hs hp)
  · intro i hi
    exact (congrFun hb i).trans (h.registers i hi)

end NLALocalIterationCandidateStatisticsPrefix
end
