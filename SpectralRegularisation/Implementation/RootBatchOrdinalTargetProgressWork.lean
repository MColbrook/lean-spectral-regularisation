module

public import SpectralRegularisation.Implementation.RootBatchTargetLaneLayoutWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation
def ordinalRow (base w j:ℕ):ℕ:=base+2*(j*w)
def TargetRowsDone (memory:ℕ→ℝ) (base scales w j:ℕ) (acceptable:ℕ→ℝ→Prop) (word:ℕ→ℝ→ℕ→ℂ):Prop:=
  ∀ ord<j,∃ P,memory (scales+ord)=P ∧ acceptable ord P ∧
    ∀ c<w,NLAPolynomialDegree.readComplex memory (ordinalRow base w ord) c=word ord P c
def OutsideTargetRows (base scales w j x:ℕ):Prop:=
  (x<base ∨ ordinalRow base w j≤x) ∧ (x<scales ∨ scales+j≤x)
theorem ordinal_row_succ (base w j:ℕ):ordinalRow base w (j+1)=ordinalRow base w j+2*w:=by unfold ordinalRow;ring
theorem ordinal_row_mono {base w i j:ℕ} (leq:i≤j):ordinalRow base w i≤ordinalRow base w j:=by
  have h:=Nat.mul_le_mul_right w leq;unfold ordinalRow;omega
theorem publish_target_row_progress {old new:ℕ→ℝ} {base scales w j m top:ℕ} {acceptable:ℕ→ℝ→Prop} {word:ℕ→ℝ→ℕ→ℂ}
    (cur:TargetRowsDone old base scales w j acceptable word) (lt:j<m)
    (separate:ordinalRow base w m≤scales) (room:scales+m≤top) (P:ℝ) (value:new (scales+j)=P) (ok:acceptable j P)
    (words:∀ c<w,NLAPolynomialDegree.readComplex new (ordinalRow base w j) c=word j P c)
    (frame:∀ x,x<top → (x<ordinalRow base w j ∨ ordinalRow base w j+2*w≤x) → x≠scales+j → new x=old x):
    TargetRowsDone new base scales w (j+1) acceptable word ∧
      ∀ x,x<top → OutsideTargetRows base scales w (j+1) x → new x=old x ∧ OutsideTargetRows base scales w j x:=by
  have gt:=ordinal_row_mono (base:=base) (w:=w) (Nat.succ_le_of_lt lt)
  rw [ordinal_row_succ] at gt
  constructor
  · intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq|prior
    · subst i;exact ⟨P,value,ok,words⟩
    · obtain ⟨p,r,good,read⟩:=cur i prior
      have below:=ordinal_row_mono (base:=base) (w:=w) (Nat.succ_le_of_lt prior)
      rw [ordinal_row_succ] at below
      refine ⟨p,(frame _ (by omega) (Or.inr (by omega)) (by omega)).trans r,good,?_⟩
      intro c hc;apply Eq.trans _ (read c hc)
      apply NLALocalIterationMixedMomentGeometry.complex_prefix _ _ (ordinalRow base w j) _ _
        (fun x hx=>frame x (by omega) (Or.inl hx) (by omega))
      omega
  · intro x hx outside
    rcases outside with ⟨hi,hs⟩
    rw [ordinal_row_succ] at hi
    have low:base≤ordinalRow base w j:=by unfold ordinalRow;omega
    refine ⟨frame x hx (by omega) (by omega),?_,?_⟩ <;> omega
end NLARootBatch.Packed
end
