module

public import SpectralRegularisation.Implementation.RootSeedProductBudgetWork

@[expose] public section

/-! Exact matrix-product bounds for a sequence of seed eliminations.
The numerical small-step budget is reused from RootSeedProductBudgetWork.
The sequence and its step properties must still come from actual execution. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedMatrixProducts
open DeterministicSpectralRegularisation NLARootSeedProductBudget
open scoped Matrix.Norms.L2Operator

def leftProduct {n : ℕ} (pairs : List (CMatrix n×CMatrix n)) : CMatrix n :=
  (pairs.map Prod.fst).prod

def rightProduct {n : ℕ} (pairs : List (CMatrix n×CMatrix n)) : CMatrix n :=
  (pairs.reverse.map Prod.snd).prod

theorem matrix_prod_norm_le (n : ℕ) (hn : 1≤n) (Ms : List (CMatrix n))
    (bound : ℝ) (hb : 0≤bound) (hM : ∀ M∈Ms,‖M‖≤bound) :
    ‖Ms.prod‖≤bound^Ms.length := by
  letI : NeZero n := ⟨by omega⟩
  revert hM
  induction Ms with
  | nil =>
    intro hM
    simp
  | cons M Ms ih =>
    intro hM
    have hHead : ‖M‖≤bound := hM M (by simp)
    have hTail : ∀ N∈Ms,‖N‖≤bound := by
      intro N hN
      exact hM N (by simp [hN])
    simp only [List.prod_cons,List.length_cons]
    calc
      ‖M*Ms.prod‖≤‖M‖*‖Ms.prod‖ := norm_mul_le _ _
      _ ≤ bound*bound^Ms.length :=
        mul_le_mul hHead (ih hTail) (norm_nonneg _) hb
      _ = bound^(Ms.length+1) := by rw [pow_succ]; ring

theorem pair_products_inverse {n : ℕ} (pairs : List (CMatrix n×CMatrix n))
    (hPair : ∀ p∈pairs,p.1*p.2=1 ∧ p.2*p.1=1) :
    leftProduct pairs*rightProduct pairs=1 ∧ rightProduct pairs*leftProduct pairs=1 := by
  revert hPair
  induction pairs with
  | nil =>
    intro hPair
    simp [leftProduct,rightProduct]
  | cons p pairs ih =>
    intro hPair
    have hHead := hPair p (by simp)
    have hTail : ∀ q∈pairs,q.1*q.2=1 ∧ q.2*q.1=1 := by
      intro q hq
      exact hPair q (by simp [hq])
    rcases ih hTail with ⟨hLR,hRL⟩
    have hl : leftProduct (p::pairs)=p.1*leftProduct pairs := rfl
    have hr : rightProduct (p::pairs)=rightProduct pairs*p.2 := by
      simp [rightProduct,List.reverse_cons,List.map_append,List.prod_append]
    rw [hl,hr]
    constructor
    · calc
        (p.1*leftProduct pairs)*(rightProduct pairs*p.2)=
            p.1*(leftProduct pairs*rightProduct pairs)*p.2 := by simp [mul_assoc]
        _ = 1 := by rw [hLR]; simpa using hHead.1
    · calc
        (rightProduct pairs*p.2)*(p.1*leftProduct pairs)=
            rightProduct pairs*(p.2*p.1)*leftProduct pairs := by simp [mul_assoc]
        _ = 1 := by rw [hHead.2]; simpa using hRL

theorem leftProduct_norm_le_one (n : ℕ) (hn : 1≤n)
    (pairs : List (CMatrix n×CMatrix n)) (hLeft : ∀ p∈pairs,‖p.1‖≤1) :
    ‖leftProduct pairs‖≤1 := by
  have hm : ∀ M∈pairs.map Prod.fst,‖M‖≤(1:ℝ) := by
    intro M hM
    rcases List.mem_map.mp hM with ⟨p,hp,rfl⟩
    exact hLeft p hp
  have h := matrix_prod_norm_le n hn (pairs.map Prod.fst) 1 (by norm_num) hm
  simpa only [leftProduct,one_pow] using h

theorem rightProduct_norm_le_power (n : ℕ) (hn : 1≤n)
    (pairs : List (CMatrix n×CMatrix n)) (eps : ℝ) (heps : 0≤eps)
    (hRight : ∀ p∈pairs,‖p.2‖≤1+eps) :
    ‖rightProduct pairs‖≤(1+eps)^pairs.length := by
  have hm : ∀ M∈pairs.reverse.map Prod.snd,‖M‖≤1+eps := by
    intro M hM
    rcases List.mem_map.mp hM with ⟨p,hp,rfl⟩
    exact hRight p (by simpa using hp)
  have h := matrix_prod_norm_le n hn (pairs.reverse.map Prod.snd) (1+eps) (by linarith) hm
  simpa only [rightProduct,List.length_map,List.length_reverse] using h

theorem seed_products_bound (n : ℕ) (hn : 1≤n)
    (pairs : List (CMatrix n×CMatrix n)) (hCount : pairs.length≤n*n)
    (hInv : ∀ p∈pairs,p.1*p.2=1 ∧ p.2*p.1=1)
    (hLeft : ∀ p∈pairs,‖p.1‖≤1)
    (hRight : ∀ p∈pairs,‖p.2‖≤1+seedEpsilon n) :
    leftProduct pairs*rightProduct pairs=1 ∧ rightProduct pairs*leftProduct pairs=1 ∧
      ‖leftProduct pairs‖≤1 ∧ ‖rightProduct pairs‖≤100/99 := by
  rcases pair_products_inverse pairs hInv with ⟨hLR,hRL⟩
  exact ⟨hLR,hRL,leftProduct_norm_le_one n hn pairs hLeft,
    le_trans (rightProduct_norm_le_power n hn pairs _ (seedEpsilon_nonnegative n) hRight)
      (seed_power_bound n pairs.length hn hCount)⟩

theorem seed_products_condition_lt (n : ℕ) (hn : 1≤n)
    (pairs : List (CMatrix n×CMatrix n)) (hCount : pairs.length≤n*n)
    (hInv : ∀ p∈pairs,p.1*p.2=1 ∧ p.2*p.1=1)
    (hLeft : ∀ p∈pairs,‖p.1‖≤1)
    (hRight : ∀ p∈pairs,‖p.2‖≤1+seedEpsilon n) :
    ‖leftProduct pairs‖*‖rightProduct pairs‖<(51:ℝ)/50 := by
  have h := seed_products_bound n hn pairs hCount hInv hLeft hRight
  have hc : ‖leftProduct pairs‖*‖rightProduct pairs‖≤100/99 := by
    calc
      _ ≤ 1*‖rightProduct pairs‖ :=
        mul_le_mul_of_nonneg_right h.2.2.1 (norm_nonneg _)
      _ ≤ 100/99 := by simpa using h.2.2.2
  exact lt_of_le_of_lt hc (by norm_num)

theorem seed_transformed_norm_bound (n : ℕ) (hn : 1≤n)
    (pairs : List (CMatrix n×CMatrix n)) (hCount : pairs.length≤n*n)
    (hInv : ∀ p∈pairs,p.1*p.2=1 ∧ p.2*p.1=1)
    (hLeft : ∀ p∈pairs,‖p.1‖≤1)
    (hRight : ∀ p∈pairs,‖p.2‖≤1+seedEpsilon n)
    (A : CMatrix n) (hA : ‖A‖≤1) :
    ‖leftProduct pairs*A*rightProduct pairs‖≤100/99 := by
  have h := seed_products_bound n hn pairs hCount hInv hLeft hRight
  have hLA : ‖leftProduct pairs‖*‖A‖≤1 := by
    calc
      _ ≤ (1:ℝ)*1 := mul_le_mul h.2.2.1 hA (norm_nonneg _) (by norm_num)
      _ = 1 := by ring
  calc
    _ ≤ ‖leftProduct pairs*A‖*‖rightProduct pairs‖ := norm_mul_le _ _
    _ ≤ (‖leftProduct pairs‖*‖A‖)*‖rightProduct pairs‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1:ℝ)*(100/99) := mul_le_mul hLA h.2.2.2 (norm_nonneg _) (by norm_num)
    _ = 100/99 := by ring

theorem seed_transformed_norm_lt_two (n : ℕ) (hn : 1≤n)
    (pairs : List (CMatrix n×CMatrix n)) (hCount : pairs.length≤n*n)
    (hInv : ∀ p∈pairs,p.1*p.2=1 ∧ p.2*p.1=1)
    (hLeft : ∀ p∈pairs,‖p.1‖≤1)
    (hRight : ∀ p∈pairs,‖p.2‖≤1+seedEpsilon n)
    (A : CMatrix n) (hA : ‖A‖≤1) :
    ‖leftProduct pairs*A*rightProduct pairs‖<2 :=
  lt_of_le_of_lt (seed_transformed_norm_bound n hn pairs hCount hInv hLeft hRight A hA)
    (by norm_num)

end NLARootSeedMatrixProducts
end
