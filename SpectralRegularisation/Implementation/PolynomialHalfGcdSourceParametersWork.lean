module

public import SpectralRegularisation.Implementation.PolynomialBalancedHalfGcdWork
public import SpectralRegularisation.Implementation.PolynomialRecursionBudgetWork

@[expose] public section

/-! Source degree/cut bounds used to instantiate the actual second-call
contracts. These are mathematical consequences, not degree/size oracles
supplied to the machine. -/

noncomputable section
namespace NLAPolynomialHalfGcdSourceParameters
open Polynomial NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdBounds
  NLAPolynomialHalfGcdLeading NLAPolynomialHalfGcdLift
variable {K : Type*} [Field K]

theorem cut_bounds (n : ℕ) (hn : 0<n) :
    let m := (n+1)/2
    let c := (n-m+1)/2
    0<m ∧ m≤n ∧ m≤m+c ∧ m+c≤2*m ∧ m+c≤n := by
  dsimp only
  omega

theorem continuing_degrees (f g : K[X]) (hf : f≠0) (hOrder : g.natDegree≤f.natDegree)
    (hn : 0<f.natDegree) :
    let P := f.natDegree+1
    let m := P/2
    let c := (f.natDegree-m+1)/2
    let R := partialTransform (m+c) f g
    let C := (act R f g).1
    let D := (act R f g).2
    ¬(D=0 ∨ D.natDegree<m) →
      C≠0 ∧ D≠0 ∧ m≤D.natDegree ∧ D.natDegree<m+c ∧ m+c≤C.natDegree ∧
      C.natDegree≤f.natDegree ∧ D.natDegree<C.natDegree ∧ C.natDegree+1≤P ∧ D.natDegree+1≤P := by
  dsimp only
  let m := (f.natDegree+1)/2
  let c := (f.natDegree-m+1)/2
  let R := partialTransform (m+c) f g
  let C := (act R f g).1
  let D := (act R f g).2
  intro hContinue
  change ¬(D=0 ∨ D.natDegree<m) at hContinue
  have hD : D≠0 := by intro h;exact hContinue (Or.inl h)
  have lower : m≤D.natDegree := by by_contra h;exact hContinue (Or.inr (by omega))
  have upper : D.natDegree<m+c := (partialTransform_stops (m+c) f g).resolve_left hD
  have cuts := cut_bounds f.natDegree hn
  have level : m+c≤f.natDegree := cuts.2.2.2.2
  have firstLower : m+c≤C.natDegree := partial_first_natDegree_ge (m+c) f g level
  have firstUpper : C.natDegree≤f.natDegree := partial_first_natDegree_le (m+c) f g hOrder
  refine ⟨partial_first_ne_zero (m+c) f g hf,hD,lower,upper,firstLower,firstUpper,upper.trans_le firstLower,
    Nat.add_le_add_right firstUpper 1,Nat.add_le_add_right (upper.le.trans level) 1⟩

theorem continuing_child_sizes (n d : ℕ) (hn : 0<n)
    (hLower : (n+1)/2≤d) (hUpper : d<(n+1)/2+(n-(n+1)/2+1)/2) :
    let P := n+1
    let a := P-P/2
    let shift := 2*(P/2)-d
    let b := d+1-shift
    0<a ∧ a<P ∧ 0<b ∧ b<a ∧ a+b≤P ∧ shift≤d ∧ b≤P := by
  dsimp only
  have lowerCut : (n+1)/2≤n := (cut_bounds n hn).2.1
  have cap : n-(n+1)/2+1=(n+1)-(n+1)/2 := by omega
  rw [cap] at hUpper
  have source := NLAPolynomialRecursionBudget.second_child_sizes (n+1) d (by omega) hLower hUpper
  dsimp only at source
  obtain ⟨shiftPos,bPos,bLt,sum,aLt,bLtP⟩ := source
  have aPos := (NLAPolynomialRecursionBudget.first_child_size (n+1) (by omega)).2.1
  have shiftBound : 2*((n+1)/2)-d≤d := by omega
  have bEq : d+1-(2*((n+1)/2)-d)=d-(2*((n+1)/2)-d)+1 := by omega
  rw [bEq]
  exact ⟨aPos,aLt,bPos,bLt,sum,shiftBound,bLtP.le⟩

theorem effective_remainder_le (C D : K[X]) (hD : D≠0) [DecidableEq K] :
    (if C%D=0 then 0 else (C%D).natDegree+1)≤D.natDegree := by
  by_cases hz : C%D=0
  · simp [hz]
  · simp only [hz,ite_false]
    have h := degree_mod_lt C hD
    rw [degree_eq_natDegree hz,degree_eq_natDegree hD] at h
    have hn : (C%D).natDegree<D.natDegree := by exact_mod_cast h
    omega

theorem capacity_bound (P M L Q : ℕ) (hP : 0<P) (hM : M≤P) (hL : L≤P)
    (hQ : Q<2*max 1 (max M L)) : Q<2*P ∧ Q≤4*P := by
  have hMax : max 1 (max M L)≤P := max_le (by omega) (max_le hM hL)
  have h := hQ.trans_le (Nat.mul_le_mul_left 2 hMax)
  exact ⟨h,by omega⟩

end NLAPolynomialHalfGcdSourceParameters
end
