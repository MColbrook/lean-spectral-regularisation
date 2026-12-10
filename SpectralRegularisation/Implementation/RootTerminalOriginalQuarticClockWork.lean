module

public import SpectralRegularisation.Implementation.RootTerminalPolynomialFrontWork
public import SpectralRegularisation.Implementation.RootLiteralDepthTwoEntryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalClock
open NLARootLocalStagePotential NLARootTerminalContinuation NLARootTerminalCompact
  NLARootCubicMainLogRate NLARootGlobalExponentBudget NLARootSeedOriginalLog

theorem terminal_prefix_overhead (n L : ℕ) (lv : 1≤L) :
    seedInitCost n L+200*(L+1)+11 ≤4000000*(n+1)^2*L := by
  have prep:=terminal_extra_round n L lv
  have sq : (n+1)^2≤(n+1)^2*L:=Nat.le_mul_of_pos_right _ lv
  have ns : n^2≤(n+1)^2*L:=(Nat.pow_le_pow_left (Nat.le_succ n) 2).trans sq
  have lg : L≤(n+1)^2*L:=by
    simpa only [one_mul] using Nat.mul_le_mul_right L (show 1≤(n+1)^2 by nlinarith)
  unfold seedInitCost extraRoundCost squareWords at *
  nlinarith only [prep,ns,lg,lv]

def quarticLogConstant : ℝ := 16*(8/Real.log 2)^12

theorem terminal_original_scale (n L : ℕ) (δ : ℝ) (hn : 2≤n) (hd : 0<δ) (half : δ<1/2)
    (minLevel : ∀ l : ℕ,l<L → (2:ℝ)^l<64*(n:ℝ)/δ) :
    ((n:ℝ)+1)^4*(L:ℝ)^12≤quarticLogConstant*(n:ℝ)^4*(Real.log ((n:ℝ)/δ))^12 := by
  let c:=NLARootRealDyadicCount.ceiling (64*(n:ℝ)/δ)
  have le : L≤c:=by by_contra! no;exact (minLevel c no).not_ge (NLARootRealDyadicCount.ceiling_spec _)
  have hδ : δ≤1:=by linarith only [half]
  have budget:=(show (L:ℝ)≤(c:ℝ) by exact_mod_cast le).trans (counter_le_logBudget n δ hn hd hδ)
  have lv:=budget.trans (logBudget_le_main_log n δ hn hd hδ)
  have lg:=pow_le_pow_left₀ (Nat.cast_nonneg _) lv 12
  have ng : (n:ℝ)+1≤2*(n:ℝ):=by
    have hn2 : (2:ℝ)≤n:=by exact_mod_cast hn
    linarith only [hn2]
  have nc:=pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)+1) ng 4
  have bound:=mul_le_mul nc lg (by positivity) (by positivity)
  calc
    _ ≤ (2*(n:ℝ))^4*((8/Real.log 2)*Real.log ((n:ℝ)/δ))^12 := bound
    _ = _ := by unfold quarticLogConstant;rw [mul_pow,mul_pow];ring

theorem price_public_terminal (K D : ℝ) (hK : 0≤K) (hD : 0≤D)
    (c n L init loop u k : ℕ) (δ : ℝ) (hd : 0<δ) (half : δ<1/2) (hn : 2≤n) (lv : 1≤L)
    (minLevel : ∀ l : ℕ,l<L → (2:ℝ)^l<64*(n:ℝ)/δ)
    (initPrice : (init:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12+(seedInitCost n L+200*(L+1)+11:ℕ))
    (loopPrice : loop≤c*(n+1)^4*L^12)
    (beforePublish : u≤2*(init+1+loop)+6*NLALiteralInputCopy.length n+38)
    (suffix : (k:ℝ)≤D*(n:ℝ)^3) :
    ((u+1+k:ℕ):ℝ)≤(2*K+(8100000+2*(c:ℝ)+D)*quarticLogConstant)*(n:ℝ)^4*(Real.log ((n:ℝ)/δ))^12 := by
  let area:=(n+1)^4*L^12
  have lbig : L≤L^12:=by simpa only [pow_one] using Nat.pow_le_pow_right lv (by decide : 1≤12)
  have nd : 1≤n+1:=by omega
  have span : (n+1)^2*L≤area:=Nat.mul_le_mul (Nat.pow_le_pow_right nd (by decide : 2≤4)) lbig
  have nc : n^3≤area:=by
    have first : n^3≤(n+1)^4:=(Nat.pow_le_pow_left (Nat.le_succ n) 3).trans (Nat.pow_le_pow_right nd (by decide : 3≤4))
    exact first.trans (Nat.le_mul_of_pos_right _ (one_le_pow₀ lv))
  have one : 1≤area:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ nd) (one_le_pow₀ lv)
  have input : NLALiteralInputCopy.length n≤4*area:=by
    unfold NLALiteralInputCopy.length
    have n2 : n^2≤area:=(Nat.pow_le_pow_left (Nat.le_succ n) 2).trans ((Nat.le_mul_of_pos_right _ lv).trans span)
    nlinarith only [n2,one]
  have base : seedInitCost n L+200*(L+1)+11≤4000000*area:=(terminal_prefix_overhead n L lv).trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 4000000 span)
  have p1:=(Nat.cast_le (α:=ℝ)).2 beforePublish
  have p2:=(Nat.cast_le (α:=ℝ)).2 (show loop≤c*area by simpa only [area,Nat.mul_assoc] using loopPrice)
  have p3:=(Nat.cast_le (α:=ℝ)).2 input
  have p4:=(Nat.cast_le (α:=ℝ)).2 base
  have nn : (1:ℝ)≤n:=by exact_mod_cast (show 1≤n by omega)
  have a1 : (1:ℝ)≤(area:ℝ):=by exact_mod_cast one
  have nC : (n:ℝ)^3≤(area:ℝ):=by exact_mod_cast nc
  have suf:=suffix.trans (mul_le_mul_of_nonneg_left nC hD)
  let G:=(Real.log ((n:ℝ)/δ))^12
  have nG : K*(n:ℝ)^3*G≤K*(n:ℝ)^4*G:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ nn (by decide : 3≤4)) hK) (by dsimp [G];positivity)
  have scaled : (area:ℝ)≤quarticLogConstant*(n:ℝ)^4*G:=by simpa only [area,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,G] using terminal_original_scale n L δ hn hd half minLevel
  have billed:=mul_le_mul_of_nonneg_left scaled (show 0≤8100000+2*(c:ℝ)+D by positivity)
  push_cast at p1 p2 p3 p4 initPrice ⊢
  dsimp only [G] at nG billed
  nlinarith only [p1,p2,p3,p4,initPrice,nG,billed,suf,a1]

#print axioms terminal_prefix_overhead
#print axioms terminal_original_scale
#print axioms price_public_terminal
end NLARootTerminalClock
end
