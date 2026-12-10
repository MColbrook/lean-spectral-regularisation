module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellGridWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry

/-- A complete binary lookup tree. Each internal split stores the last
key of its left subtree, so the first matching source survives a tie. -/
def lowerPosition (keys:ℕ→ℝ) (z:ℝ):ℕ→ℕ→ℕ
  | 0,a=>a
  | h+1,a=>let w:=2^h; let b:=a+w
            if keys (b-1)<z then lowerPosition keys z h b else lowerPosition keys z h a

theorem lower_position_window (keys:ℕ→ℝ) (z:ℝ) (h a:ℕ):
    a≤lowerPosition keys z h a ∧ lowerPosition keys z h a<a+2^h:=by
  induction h generalizing a with
  | zero=>simp [lowerPosition]
  | succ h ih=>
    rw [lowerPosition,pow_succ]
    split_ifs with step
    · have lim:=ih (a+2^h);omega
    · have lim:=ih a
      have p:0<(2:ℕ)^h:=by positivity
      omega

theorem lower_position_correct (keys:ℕ→ℝ) (z:ℝ) (h a:ℕ) (sorted:Monotone keys):
    (∀ j : ℕ, a ≤ j → j < lowerPosition keys z h a → keys j < z) ∧
    ((∃ j : ℕ, a ≤ j ∧ j < a+2^h ∧ z ≤ keys j) → z ≤ keys (lowerPosition keys z h a)):=by
  induction h generalizing a with
  | zero=>simp only [lowerPosition,pow_zero];constructor
          · intro j ha hj;omega
          · rintro ⟨j,lo,hi,haveKey⟩;have eq:j=a:=by omega
            simpa [eq] using haveKey
  | succ h ih=>
    have pos:0<(2:ℕ)^h:=by positivity
    rw [lowerPosition];split_ifs with right
    · obtain ⟨prior,existsOK⟩:=ih (a+2^h)
      constructor
      · intro j lo hi
        by_cases ll:j<a+2^h
        · exact (sorted (show j≤a+2^h-1 by omega)).trans_lt right
        · exact prior j (by omega) hi
      · rintro ⟨j,lo,hi,hit⟩
        apply existsOK
        have jlo:a+2^h≤j:=by
          by_contra bad
          exact ((sorted (show j≤a+2^h-1 by omega)).trans_lt right).not_ge hit
        refine ⟨j,jlo,?_,hit⟩
        rw [pow_succ] at hi;omega
    · obtain ⟨prior,existsOK⟩:=ih a
      refine ⟨prior,fun _=>existsOK ⟨a+2^h-1,by omega,by omega,le_of_not_gt right⟩⟩

theorem lower_position_match (keys:ℕ→ℝ) (z:ℝ) (h a:ℕ) (sorted:Monotone keys)
    (existsKey:∃ j,a≤j ∧ j<a+2^h ∧ keys j=z):
    keys (lowerPosition keys z h a)=z ∧ ∀ j,a≤j → j<lowerPosition keys z h a → keys j<z:=by
  obtain ⟨j,lo,hi,hit⟩:=existsKey
  obtain ⟨before,atKey⟩:=lower_position_correct keys z h a sorted
  have lower:=atKey ⟨j,lo,hi,hit.ge⟩
  have pos:lowerPosition keys z h a≤j:=by
    by_contra bad;exact (before j lo (by omega)).ne hit
  exact ⟨le_antisymm ((sorted pos).trans hit.le) lower,before⟩
end NLARootBatch.MomentGeometry
end
