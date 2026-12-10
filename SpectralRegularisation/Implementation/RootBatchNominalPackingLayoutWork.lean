module

public import SpectralRegularisation.Implementation.RootBatchExecutedNominalLedgerCellWork
public import SpectralRegularisation.Implementation.RootBatchMomentRowsCountedWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.Log.Nominal
open DeterministicSpectralRegularisation NLAPolynomialDegree
structure Layout where
  n:ℕ
  k:ℕ
  bank:ℕ
  left:ℕ
  right:ℕ
  input:recordBase n bank k ≤ left
  split:left+2*(n*k) ≤ right
def Layout.leftAt (z:Layout)(j i:ℕ):=z.left+2*(i*z.k+j)
def Layout.rightAt (z:Layout)(j i:ℕ):=z.right+2*(j*z.n+i)
def Layout.value (z:Layout)(src:ℕ→ℝ)(j:ℕ)(i:Fin z.n):ℂ × ℂ:=
  let term:=storedTerm z.n (recordBase z.n z.bank j) src
  (term.t*(term.u0 i:ℂ),(term.v0 i:ℂ))
def Before (j i a b:ℕ):Prop:=a < j ∨ a=j ∧ b < i
structure Filled (z:Layout)(src mem:ℕ→ℝ)(j i:ℕ):Prop where
  words:∀ a:Fin z.k,∀ b:Fin z.n, Before j i a.val b.val →
    NLAPolynomialDegree.readComplex mem (z.leftAt a.val b.val) 0=(z.value src a.val b).1 ∧
    NLAPolynomialDegree.readComplex mem (z.rightAt a.val b.val) 0=(z.value src a.val b).2
  old:∀x,x < z.left ∨ z.right+2*(z.k*z.n) ≤ x → mem x=src x
theorem flat_lt {m n i j:ℕ}(hi:i < m)(hj:j < n):i*n+j < m*n:=by
  have h:=Nat.mul_le_mul_right n (show i+1 ≤ m by omega)
  rw [Nat.add_mul,one_mul] at h;omega
theorem flat_injective {n i j a b:ℕ}(hj:j < n)(hb:b < n)(h:i*n+j=a*n+b):i=a ∧ j=b:=by
  have hi:i=a:=by
    by_contra ne
    rcases lt_or_gt_of_ne ne with sm|sm
    · have almost:=Nat.mul_le_mul_right n (show i+1 ≤ a by omega)
      rw [Nat.add_mul,one_mul] at almost;omega
    · have almost:=Nat.mul_le_mul_right n (show a+1 ≤ i by omega)
      rw [Nat.add_mul,one_mul] at almost;omega
  subst a;exact ⟨rfl,by omega⟩
theorem slots_separate (z:Layout){j i:ℕ}(hj:j < z.k)(hi:i < z.n):
    z.left ≤ z.leftAt j i ∧ z.leftAt j i+2 ≤ z.right ∧ z.right ≤ z.rightAt j i ∧ z.rightAt j i+2 ≤ z.right+2*(z.k*z.n):=by
  have a:=flat_lt hi hj;have b:=flat_lt hj hi;have c:=z.split
  dsimp [Layout.leftAt,Layout.rightAt];omega
theorem unequal_slots (z:Layout){j i a b:ℕ}(hj:j < z.k)(hi:i < z.n)(ha:a < z.k)(hb:b < z.n)(ne:a≠j ∨ b≠i):
    (z.leftAt a b+2 ≤ z.leftAt j i ∨ z.leftAt j i+2 ≤ z.leftAt a b) ∧
    (z.rightAt a b+2 ≤ z.rightAt j i ∨ z.rightAt j i+2 ≤ z.rightAt a b):=by
  have H:b*z.k+a≠i*z.k+j:=by intro h;have e:=flat_injective ha hj h;rcases ne with no|no;exact no e.2;exact no e.1
  have G:a*z.n+b≠j*z.n+i:=by intro h;have e:=flat_injective hb hi h;rcases ne with no|no;exact no e.1;exact no e.2
  dsimp [Layout.leftAt,Layout.rightAt];omega
theorem before_wrap (z:Layout){src mem:ℕ→ℝ}{j:ℕ}(done:Filled z src mem j z.n):Filled z src mem (j+1) 0:=by
  refine ⟨?_,done.old⟩
  intro a b old
  apply done.words a b
  have hb:=b.isLt
  unfold Before at old ⊢;omega
end NLARootBatch.Log.Nominal
end
