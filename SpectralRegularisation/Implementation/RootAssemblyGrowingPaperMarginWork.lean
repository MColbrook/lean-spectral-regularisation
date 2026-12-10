module

public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceStarter
/-- The original starter estimate with slack for all 2^16*n²*L radial steps and the two-sided thin core. -/
theorem paper_radial_exponents (n L:ℕ) (pn:2≤n) (pl:1≤L):
    let d:=n*(n-1)
    let g:=L*d+4+2*d
    let e:=3*L+2*(L+322*n*L)+1
    let s:=42+5*L+(L*d+4)+10+13*L+3*d
    s+2*e+g*(n-1)+(2^16*n^2*L)*(60*L)+2*(n-1)≤(256*n*L)^8 ∧ 4+2*(L+322*n*L)≤(256*n*L)^8:=by
  intro d g e s
  let x:=n*L
  have nx:n≤x:=by simpa only [mul_one] using Nat.mul_le_mul_left n pl
  have lx:L≤x:=by simpa only [one_mul] using Nat.mul_le_mul_right L (show 1≤n by omega)
  have x1:1≤x:=le_trans (by omega : 1≤n) nx
  have a:n-1≤x:=(Nat.sub_le n 1).trans nx
  have dd:d≤x^2:=by simpa only [pow_two,d] using Nat.mul_le_mul nx a
  have u:L*d≤x^3:=by simpa only [pow_succ,pow_one,mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul lx dd
  have p1:x≤x^4:=by simpa only [pow_one] using (pow_le_pow_right₀ x1 (by decide:1≤4))
  have p2:x^2≤x^4:=pow_le_pow_right₀ x1 (by decide)
  have p3:x^3≤x^4:=pow_le_pow_right₀ x1 (by decide)
  have g3:g≤7*x^3:=by
    have a2:x^2≤x^3:=pow_le_pow_right₀ x1 (by decide)
    have p:1≤x^3:=one_le_pow₀ x1
    dsimp only [g];omega
  have g4:g*(n-1)≤7*x^4:=by
    have q:=Nat.mul_le_mul g3 a
    nlinarith only [q]
  have scale:n*L=x:=rfl
  have basis:L+322*n*L≤323*x:=by nlinarith only [lx,scale]
  have e1:e≤650*x:=by dsimp only [e];nlinarith only [basis,lx,x1]
  have h4:1≤x^4:=one_le_pow₀ x1
  have s4:s≤90*x^4:=by dsimp only [s];omega
  have round:(2^16*n^2*L)*(60*L)=3932160*x^2:=by dsimp only [x];ring
  have outer:4000000*x^4≤(256*n*L)^8:=by
    have p4:(256*x)^4≤(256*x)^8:=pow_le_pow_right₀ (by omega) (by decide)
    rw [show 256*n*L=256*x by dsimp only [x];ring]
    refine le_trans ?_ p4
    calc
      4000000*x^4≤256^4*x^4:=Nat.mul_le_mul_right _ (by decide)
      _=(256*x)^4:=(mul_pow _ _ _).symm
  exact ⟨(show s+2*e+g*(n-1)+(2^16*n^2*L)*(60*L)+2*(n-1)≤4000000*x^4 by omega).trans outer,
    (show 4+2*(L+322*n*L)≤4000000*x^4 by omega).trans outer⟩
end NLARootBatch.ReferenceStarter
end
