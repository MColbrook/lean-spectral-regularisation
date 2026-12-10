module

public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionRowExecutionWork
public import SpectralRegularisation.Implementation.SeedDescendingVandermondeMemoryWork

@[expose] public section

/-! Point-update and final-tail recurrence consequences of the actual row.
The zero prefix is an invariant proved by the descending column loop. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionRow
open DeterministicSpectralRegularisation NLAComplexSelectionMemory
  NLASeedTriangularSubstitutionRowDot NLASeedTriangularSubstitutionMemory
  NLASeedDescendingVandermondeMemory
open scoped BigOperators

theorem Result.prefix {initial final : MachineState} (h : Result initial final)
    (hS : initial.indices 101003+2*(initial.indices 101000*initial.indices 101000) ≤ initial.indices 101004)
    (x : ℕ) (hx : x < initial.indices 101003) : final.memory x=initial.memory x := by
  apply h.memory x <;> omega

theorem Result.basis_word_update {initial final : MachineState} (h : Result initial final)
    (hS : initial.indices 101003+2*(initial.indices 101000*initial.indices 101000) ≤ initial.indices 101004)
    (t : ℕ) (ht : t < initial.indices 101000*initial.indices 101000) :
    word final.memory (initial.indices 101003) t=
      if t=initial.indices 101101*initial.indices 101000+initial.indices 101100 then
        rowDot initial.memory (initial.indices 101000) (initial.indices 101001) (initial.indices 101003)
          (initial.indices 101101) (initial.indices 101100)/divisor initial
      else word initial.memory (initial.indices 101003) t := by
  by_cases he : t=initial.indices 101101*initial.indices 101000+initial.indices 101100
  · rw [if_pos he,he]
    exact h.entry
  · rw [if_neg he]
    apply Complex.ext
    · exact h.memory _ (by omega) (by omega) (Or.inl (by omega))
    · exact h.memory _ (by omega) (by omega) (Or.inl (by omega))

theorem Result.input_word {initial final : MachineState} (h : Result initial final)
    (hS : initial.indices 101003+2*(initial.indices 101000*initial.indices 101000) ≤ initial.indices 101004)
    (base count j : ℕ) (hbefore : base+2*count ≤ initial.indices 101003) (hj : j < count) :
    word final.memory base j=word initial.memory base j := by
  apply Complex.ext
  · exact h.prefix hS _ (by omega)
  · exact h.prefix hS _ (by omega)

theorem Result.updated_row_recurrence {initial final : MachineState} (h : Result initial final)
    (hS : initial.indices 101003+2*(initial.indices 101000*initial.indices 101000) ≤ initial.indices 101004)
    (hj : initial.indices 101100 < initial.indices 101000) (hz : divisor initial≠0)
    (hZero : ∀ k : Fin (initial.indices 101000),k.val ≤ initial.indices 101101 →
      word initial.memory (initial.indices 101003) (k.val*initial.indices 101000+initial.indices 101100)=0) :
    divisor initial*word final.memory (initial.indices 101003)
        (initial.indices 101101*initial.indices 101000+initial.indices 101100)=
      ∑ k : Fin (initial.indices 101000),if initial.indices 101101 < k.val then
        word initial.memory (initial.indices 101001) (initial.indices 101101*initial.indices 101000+k.val)*
          word final.memory (initial.indices 101003) (k.val*initial.indices 101000+initial.indices 101100) else 0 := by
  rw [h.entry]
  have hm : divisor initial*(rowDot initial.memory (initial.indices 101000) (initial.indices 101001)
      (initial.indices 101003) (initial.indices 101101) (initial.indices 101100)/divisor initial)=
      rowDot initial.memory (initial.indices 101000) (initial.indices 101001)
        (initial.indices 101003) (initial.indices 101101) (initial.indices 101100) := by
    field_simp [hz]
  rw [hm]
  unfold rowDot
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hki : initial.indices 101101 < k.val
  · rw [if_pos hki]
    have hne : k.val*initial.indices 101000+initial.indices 101100≠
        initial.indices 101101*initial.indices 101000+initial.indices 101100 := by
      intro he
      have hd:=congrArg (fun t=>t/initial.indices 101000) he
      rw [flatten_div _ _ _ hj,flatten_div _ _ _ hj] at hd
      omega
    have hw:=h.basis_word_update hS (k.val*initial.indices 101000+initial.indices 101100)
      (flatten_lt _ _ _ k.is_lt hj)
    rw [if_neg hne] at hw
    rw [hw]
  · rw [if_neg hki,hZero k (by omega),mul_zero]

end NLASeedTriangularSubstitutionRow
end
