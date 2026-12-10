module

/- Elementary ordering and initial-zero-segment facts for the final arrays.
   All finite indices here are mathematical output interpretation. -/
public import SpectralRegularisation.Implementation.RootRadiusEndpointContractWork

@[expose] public section

noncomputable section
namespace NLARootRadiusArrayOrder
open NLARootRadiusEndpointContract NLARootRadiusNumerics NLARootRadiusEndpoints

theorem two_segment_monotone (m n k : ℕ) (hDimension : k+n = m) (f : ℕ → ℝ) (v : ℝ)
    (hZero : ∀ i < k, f i = v)
    (hPositive : Monotone (fun j : Fin n => f (k+j.val)))
    (hFloor : ∀ j : Fin n, v ≤ f (k+j.val)) : Monotone (fun i : Fin m => f i.val) := by
  intro i j hij
  have hOrder : i.val ≤ j.val := hij
  change f i.val ≤ f j.val
  by_cases hi : i.val < k
  · by_cases hj : j.val < k
    · rw [hZero i.val hi,hZero j.val hj]
    · let j' : Fin n := ⟨j.val-k,by have h := j.isLt;omega⟩
      have hEq : k+j'.val = j.val := by dsimp [j'];omega
      rw [hZero i.val hi]
      simpa only [hEq] using hFloor j'
  · have hj : k ≤ j.val := by omega
    let i' : Fin n := ⟨i.val-k,by have h := i.isLt;omega⟩
    let j' : Fin n := ⟨j.val-k,by have h := j.isLt;omega⟩
    have hI : k+i'.val = i.val := by dsimp [i'];omega
    have hJ : k+j'.val = j.val := by dsimp [j'];omega
    have hLe : i' ≤ j' := by change i.val-k ≤ j.val-k;omega
    simpa only [hI,hJ] using hPositive hLe

theorem initial_zero_segment (m : ℕ) (f : ℕ → ℝ)
    (hNonnegative : ∀ i < m, 0 ≤ f i) (hMonotone : Monotone (fun i : Fin m => f i.val)) :
    ∃ cut ≤ m, (∀ i < cut, f i = 0) ∧ (∀ i, cut ≤ i → i < m → 0 < f i) := by
  classical
  by_cases hExists : ∃ i : ℕ, i < m ∧ 0 < f i
  · let cut := Nat.find hExists
    have hCut := Nat.find_spec hExists
    change cut < m ∧ 0 < f cut at hCut
    refine ⟨cut,hCut.1.le,?_,?_⟩
    · intro i hi
      have him : i < m := hi.trans hCut.1
      have hNot : ¬0 < f i := by
        intro h
        have hMin := Nat.find_min' hExists ⟨him,h⟩
        change cut ≤ i at hMin
        omega
      exact le_antisymm (le_of_not_gt hNot) (hNonnegative i him)
    · intro i hi him
      have h := hMonotone (show (⟨cut,hCut.1⟩ : Fin m) ≤ ⟨i,him⟩ from hi)
      change f cut ≤ f i at h
      exact hCut.2.trans_le h
  · refine ⟨m,le_rfl,?_,?_⟩
    · intro i hi
      have hNot : ¬0 < f i := by intro h;exact hExists ⟨i,hi,h⟩
      exact le_antisymm (le_of_not_gt hNot) (hNonnegative i hi)
    · intro i hi him;omega

theorem EndpointSpec.lower_nonnegative {m B : ℕ} {r l u : ℝ} (h : EndpointSpec m B r l u) : 0 ≤ l := by
  rcases h.2.2.1 with hz|hp
  · exact hz.1 ▸ le_rfl
  · exact hp.1.le

theorem ordered_endpoint_initial_segment (m B : ℕ) (r l u : ℕ → ℝ)
    (hSpec : ∀ i < m, EndpointSpec m B (r i) (l i) (u i))
    (hMonotone : Monotone (fun i : Fin m => l i.val)) :
    ∃ cut ≤ m,
      (∀ i < cut, l i = 0 ∧ u i = (1+relativeRadiusError m)*threshold B) ∧
      (∀ i, cut ≤ i → i < m → 0 < l i ∧ u i/l i ≤ 1+4*relativeRadiusError m) := by
  obtain ⟨cut,hCut,hBefore,hAfter⟩ := initial_zero_segment m l
    (fun i hi => EndpointSpec.lower_nonnegative (hSpec i hi)) hMonotone
  refine ⟨cut,hCut,?_,?_⟩
  · intro i hi
    have hZero := hBefore i hi
    rcases (hSpec i (lt_of_lt_of_le hi hCut)).2.2.1 with hz|hp
    · exact hz
    · rw [hZero] at hp;exact (lt_irrefl 0 hp.1).elim
  · intro i hi him
    have hPositive := hAfter i hi him
    rcases (hSpec i him).2.2.1 with hz|hp
    · rw [hz.1] at hPositive;exact (lt_irrefl 0 hPositive).elim
    · exact hp

end NLARootRadiusArrayOrder
end
