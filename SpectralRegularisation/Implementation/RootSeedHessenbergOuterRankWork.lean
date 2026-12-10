module

public import SpectralRegularisation.Implementation.RootSeedHessenbergOuterControlWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergPair
open DeterministicSpectralRegularisation NLARootSeedHessenbergStep

def outerRank (n j q : ℕ) : ℕ := n*n-(j*n+q)

theorem outer_position_bound {n j q : ℕ} (hlo : j+2 ≤ q) (hhi : q ≤ n) : j*n+q<n*n := by
  have hnp : 0<n:=by omega
  have hj : j+1<n:=by omega
  have hm : (j+1)*n<n*n:=Nat.mul_lt_mul_of_pos_right hj hnp
  have hb : j*n+q ≤ (j+1)*n := by rw [Nat.add_mul,Nat.one_mul];omega
  exact lt_of_le_of_lt hb hm

theorem outer_rank_advance {n j q : ℕ} (hlo : j+2 ≤ q) (hactive : q<n) :
    let j':=if q+1<n then j else j+1
    let q':=if q+1<n then q+1 else j+3
    j'+2 ≤ q' ∧ q' ≤ n ∧ outerRank n j' q'<outerRank n j q := by
  dsimp
  have hold:=outer_position_bound hlo (Nat.le_of_lt hactive)
  by_cases hq : q+1<n
  · simp only [if_pos hq]
    have hlow : j+2 ≤ q+1:=by omega
    have hhigh : q+1 ≤ n:=by omega
    have hnew:=outer_position_bound hlow hhigh
    refine ⟨hlow,hhigh,?_⟩
    unfold outerRank;omega
  · simp only [if_neg hq]
    have hlow : j+1+2 ≤ j+3:=by omega
    have hhigh : j+3 ≤ n:=by omega
    have hnew:=outer_position_bound hlow hhigh
    have hm : (j+1)*n=j*n+n:=by ring
    refine ⟨hlow,hhigh,?_⟩
    unfold outerRank
    rw [hm] at hnew ⊢
    omega

theorem prefix_complete_of_near_end {n : ℕ} (H : CMatrix n) (j : ℕ)
    (hH : hessenbergPrefix H j) (hEnd : n ≤ j+2) : hessenbergPrefix H n := by
  intro row col hcol hrow
  by_cases hj : col.val<j
  · exact hH row col hj hrow
  · have hr:=row.isLt
    omega

end NLARootSeedHessenbergPair
end
