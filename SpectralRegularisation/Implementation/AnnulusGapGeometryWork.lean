module

/- The actual gap test supports the source's midpoint circle and rational
   relative margin, including equality in L=psi*U. Pure kernel arithmetic. -/
public import SpectralRegularisation.Implementation.AnnulusQueryNumericsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusGapGeometry
open NLAAnnulusNumerics NLAAnnulusQueryNumerics

theorem gap_midpoint_margins (m : ℕ) (hm : 2 ≤ m) (u l : ℝ)
    (hu : 0 < u) (hGap : psi m*u ≤ l) :
    0 < (u+l)/2 ∧ u < (u+l)/2 ∧ (u+l)/2 < l ∧
      u ≤ (1-separationFraction m)*((u+l)/2) ∧
      (1+separationFraction m)*((u+l)/2) ≤ l := by
  have hp := one_lt_psi (by omega : 0 < m)
  have hDiff : u < l := (lt_mul_of_one_lt_left hu hp).trans_le hGap
  have hd : 0 < psi m+1 := by linarith
  have hA : (1-separationFraction m)*((u+l)/2)=(u+l)/(psi m+1) := by
    unfold separationFraction
    field_simp
    ring
  have hB : (1+separationFraction m)*((u+l)/2)=psi m*(u+l)/(psi m+1) := by
    unfold separationFraction
    field_simp
    ring
  refine ⟨by linarith,by linarith,by linarith,?_,?_⟩
  · rw [hA]
    apply (le_div_iff₀ hd).mpr
    nlinarith only [hGap]
  · rw [hB]
    apply (div_le_iff₀ hd).mpr
    nlinarith only [hGap]

theorem gap_midpoint_bounded (u l cap : ℝ) (hGap : u < l) (hCap : l ≤ cap) :
    (u+l)/2 < cap := by linarith

theorem enclosed_gap_split (m k : ℕ) (hk : 0 < k) (hkm : k < m)
    (r L U : Fin m → ℝ) (hL : Monotone L) (hU : Monotone U)
    (hLower : ∀ i,L i ≤ r i) (hUpper : ∀ i,r i ≤ U i)
    (radius inner outer : ℝ)
    (hInner : U ⟨k-1,by omega⟩ ≤ inner) (hOuter : outer ≤ L ⟨k,hkm⟩)
    (hStrictInner : inner < radius) (hStrictOuter : radius < outer) :
    (∀ i : Fin m,i.val < k → r i ≤ inner) ∧
      (∀ i : Fin m,k ≤ i.val → outer ≤ r i) ∧
      (∀ i : Fin m,r i < radius ↔ i.val < k) := by
  have hIn : ∀ i : Fin m,i.val < k → r i ≤ inner := by
    intro i hi
    exact (hUpper i).trans ((hU (by change i.val ≤ k-1;omega)).trans hInner)
  have hOut : ∀ i : Fin m,k ≤ i.val → outer ≤ r i := by
    intro i hi
    exact hOuter.trans ((hL (by exact hi)).trans (hLower i))
  refine ⟨hIn,hOut,?_⟩
  intro i
  constructor
  · intro h
    by_contra hi
    have hO := hOut i (by omega)
    linarith
  · intro h
    exact (hIn i h).trans_lt hStrictInner

end NLAAnnulusGapGeometry
end
