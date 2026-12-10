module

/- Bounds the actual weighted-tree clock by the checked fixed Toom rate.
   Real powers/logarithms are analysis only; no new machine opcodes. -/
public import SpectralRegularisation.Implementation.PolynomialWeightedTreeExecutionWork
public import SpectralRegularisation.Implementation.PolynomialProductTreeRuntimeWork

@[expose] public section

noncomputable section
namespace NLAPolynomialWeightedTreeRuntime
open NLAPolynomialClientRuntime NLAPolynomialProductTreeLayout

def levelConstant (M : ℕ) : ℝ := 2*NLAPolynomialProductTreeRuntime.levelConstant M+108

theorem bodyClock_le_product_body (k K h : ℕ) :
    NLAPolynomialWeightedTreeBody.bodyClock k K h ≤
      2*NLAPolynomialProductTreeRootBody.bodyClock k K h+
        44*nodeCount K (h+1)*coefficientCapacity h+20*nodeCount K (h+1) := by
  let A := nodeCount K (h+1)
  let P := coefficientCapacity h
  let T := NLAToomRootExecution.rootClock k P
  have hSub := Nat.mul_le_mul_left (22*A) (Nat.sub_le (2*P) 1)
  change 3*A+A*(2*T+22*(2*P-1)+34+13)+47≤2*(3*A+A*(T+12)+40)+44*A*P+20*A
  nlinarith only [hSub]

theorem weighted_body_bound (M K h : ℕ) (hM : 0<M) (hh : h<K) :
    (NLAPolynomialWeightedTreeBody.bodyClock (2^M) K h:ℝ)≤levelConstant M*((2:ℝ)^K)^exponent M := by
  let A := nodeCount K (h+1)
  let R := 2^h
  let L := 2^K
  let P := coefficientCapacity h
  let V : ℝ := (L:ℝ)^exponent M
  have hR : 0<R := pow_pos (by decide) _
  have hL : 0<L := pow_pos (by decide) _
  have hAR : A*R≤L := by
    change 2^(K-(h+1))*2^h≤2^K
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hA : A≤L := (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left A (show 1≤R by omega) : A≤A*R).trans hAR
  have hAP : A*P≤2*L := by
    change A*(R+1)≤2*L
    nlinarith only [hAR,hA]
  have hNatural := natural_le_power M L (by omega)
  have hALinear : (A:ℝ)≤V := (by exact_mod_cast hA : (A:ℝ)≤L).trans hNatural
  have hAPLinear : (A:ℝ)*(P:ℝ)≤2*V := by
    have hc : (A:ℝ)*(P:ℝ)≤2*(L:ℝ) := by exact_mod_cast hAP
    linarith only [hc,hNatural]
  have hOld := NLAPolynomialProductTreeRuntime.product_body_bound M K h hM hh
  have hNat := bodyClock_le_product_body (2^M) K h
  have hReal : (NLAPolynomialWeightedTreeBody.bodyClock (2^M) K h:ℝ)≤
      2*(NLAPolynomialProductTreeRootBody.bodyClock (2^M) K h:ℝ)+44*(A:ℝ)*(P:ℝ)+20*(A:ℝ) := by
    exact_mod_cast hNat
  have hV : V=((2:ℝ)^K)^exponent M := by simp [V,L]
  rw [←hV] at hOld ⊢
  dsimp only [levelConstant]
  nlinarith only [hOld,hReal,hAPLinear,hALinear]

theorem weighted_loop_bound (M K remaining h : ℕ) (hM : 0<M) (hCount : h+remaining=K) :
    (NLAPolynomialWeightedTreeLoop.loopClock (2^M) K h remaining:ℝ)≤
      (remaining:ℝ)*(levelConstant M*((2:ℝ)^K)^exponent M+2)+1 := by
  induction remaining generalizing h with
  | zero => simp [NLAPolynomialWeightedTreeLoop.loopClock]
  | succ remaining ih =>
    have hBody := weighted_body_bound M K h hM (by omega)
    have hTail := ih (h+1) (by omega)
    simp only [NLAPolynomialWeightedTreeLoop.loopClock,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at *
    nlinarith only [hBody,hTail]

theorem weighted_tree_bound (M m : ℕ) (hM : 0<M) :
    (NLAPolynomialWeightedTreeExecution.treeClock (2^M) m:ℝ)≤
      3*(Nat.clog 2 m:ℝ)+54*((2:ℝ)^Nat.clog 2 m)+86+
        (Nat.clog 2 m:ℝ)*((NLAPolynomialProductTreeRuntime.levelConstant M+levelConstant M)*
          ((2:ℝ)^Nat.clog 2 m)^exponent M+4) := by
  have hProduct := NLAPolynomialProductTreeRuntime.product_tree_bound M m hM
  have hLoop := weighted_loop_bound M (Nat.clog 2 m) (Nat.clog 2 m) 0 hM (by omega)
  simp only [NLAPolynomialWeightedTreeExecution.treeClock,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at *
  nlinarith only [hProduct,hLoop]

end NLAPolynomialWeightedTreeRuntime
