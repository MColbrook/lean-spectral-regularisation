module

public import SpectralRegularisation.Implementation.RootAssemblyQRAdjointPassWork
public import SpectralRegularisation.Implementation.RootAssemblyQRTwoPassWork
public import SpectralRegularisation.Implementation.RootAssemblyQRDyadicErrorsWork
public import SpectralRegularisation.Implementation.RootAssemblyQRNormalizedColumnWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open ContinuousLinearMap
open scoped InnerProduct
variable {U V:Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- One mixed-precision column step with two actual coefficient vectors and
two actual packed subtraction vectors. The upper normalization scalar
is the corresponding diagonal of R. The paper's distance estimate supplies
the strictly positive residual input at this stage. -/
theorem two_pass_normalized_column (Q:U →L[ℂ] V) (x:V) (a₁ a₂:U) (y₁ y₂:V)
    (n b:ℕ) (hn:1≤n) (budget:(2*n)^4≤2^b) (d:ℝ) :
    let s:=((2:ℝ)^b)⁻¹
    let e:=‖(Q†) ∘L Q-ContinuousLinearMap.id ℂ U‖
    let u:=x-y₁-y₂
    let q:V:=(d:ℂ)⁻¹ • u
    e≤(n:ℝ)*s^2 → ‖x‖≤2 → ‖a₁-(Q†) x‖≤s^20 → ‖y₁-Q a₁‖≤s^20 →
    ‖a₂-(Q†) (x-y₁)‖≤s^20 → ‖y₂-Q a₂‖≤s^20 → (4/5:ℝ)*s≤‖u‖ →
    ‖u‖≤d → d≤(1+s^10)*‖u‖ →
    ‖a₁‖<4 ∧ ‖x-y₁‖<4 ∧ ‖a₂‖<4 ∧ ‖u‖<4 ∧
    ‖(Q†) u‖≤4*e^2+5*s^20 ∧ 0<d ∧ ‖(Q†) q‖≤s^2 ∧ |‖q‖^2-1|≤s^2 ∧
    ‖Q (a₁+a₂)+(d:ℂ) • q-x‖≤s^8:=by
  intro s e u q eb xc fa fy sa sy away dl du
  obtain ⟨ps,tiny,floor⟩:=precision_floor hn budget
  change 0<s at ps
  change s≤1/16 at tiny
  change 16*(n:ℝ)^2*s≤1 at floor
  have nn:(1:ℝ)≤n:=by exact_mod_cast hn
  have en:0≤e:=norm_nonneg _
  have s1:s≤1:=by linarith only [tiny]
  have ns:n*s^2≤(n:ℝ)^2*s:=by
    have rest:s≤(n:ℝ):=s1.trans nn
    have z:=mul_le_mul_of_nonneg_left rest (by positivity:0≤(n:ℝ)*s)
    nlinarith only [z]
  have es:e≤1/16:=by linarith only [floor,ns,eb]
  have hsmall:s^20≤1/16:=by
    have h:s^20≤s:=by simpa only [pow_one] using pow_le_pow_of_le_one ps.le s1 (by decide:1≤20)
    exact h.trans tiny
  obtain ⟨op,adj,gram,contract⟩:=adjoint_pass_bounds Q es (le_refl _)
  obtain ⟨c1,r1,c2,r2,inner,recon⟩:=two_pass Q (Q†) en es hsmall op adj gram contract x a₁ a₂ y₁ y₂ xc fa fy sa sy
  have rp:0<‖u‖:=by linarith only [ps,away]
  have dp:0<d:=rp.trans_le dl
  obtain ⟨back,normq,normt⟩:=normalized_formulas (Q†) u dp
  have small:=normalized_overlap ps tiny (by positivity:0≤(n:ℝ)) floor en eb (away.trans dl)
  refine ⟨c1,r1,c2,r2,inner,dp,?_,?_,?_⟩
  · change ‖(Q†) (((d:ℂ)⁻¹) • u)‖≤s^2
    rw [normt]
    exact (div_le_div_of_nonneg_right inner dp.le).trans small
  · change |‖((d:ℂ)⁻¹) • u‖^2-1|≤s^2
    rw [normq]
    exact normalized_square ps tiny rp dl du
  · change ‖Q (a₁+a₂)+(d:ℂ) • (((d:ℂ)⁻¹) • u)-x‖≤s^8
    rw [back]
    exact recon.trans (reconstruction_precision ps tiny)
end NLARootMixedQR
end
