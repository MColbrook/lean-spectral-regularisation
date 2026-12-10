module


public import SpectralRegularisation.Implementation.RootAssemblyFirstPublicOutputWork
public import SpectralRegularisation.Implementation.RootAssemblyPrivateCallReturnWork

@[expose] public section


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootIndividualReference
open NLARootAssemblyFirstPublicLayout NLARootAssemblyPrivateReturn

/-- A call at tolerance delta/64 increases the parent's logarithm by at most
a factor four. This bounds the actual measured child at any positive order. -/
theorem child_log_bound {n d:ℕ} {δ:ℝ} (hn:2≤n) (hd:0<d) (dn:d≤n) (pos:0<δ) (half:δ<1/2):
    0≤Real.log ((d:ℝ)/(δ/64)) ∧ Real.log ((d:ℝ)/(δ/64)) ≤4*Real.log ((n:ℝ)/δ):=by
  let r:ℝ:=n/δ
  have nr:(2:ℝ)≤n:=by exact_mod_cast hn
  have dr:(1:ℝ)≤d:=by exact_mod_cast hd
  have compare:(d:ℝ)≤n:=by exact_mod_cast dn
  have base:4≤r:=(le_div_iff₀ pos).mpr (by linarith)
  have rp:0<r:=by linarith
  have child:1≤(d:ℝ)/(δ/64):=(one_le_div (by positivity)).mpr (by linarith)
  refine ⟨Real.log_nonneg child,?_⟩
  have bound:(d:ℝ)/(δ/64)≤64*r:=by
    dsimp only [r]
    rw [div_div_eq_mul_div]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right compare (by norm_num : (0:ℝ)≤64)) pos.le).trans_eq (by ring)
  have pow64:(64:ℝ)≤r^3:=(by norm_num : (64:ℝ)=4^3).le.trans (pow_le_pow_left₀ (by norm_num) base 3)
  have all: (d:ℝ)/(δ/64)≤r^4:=bound.trans ((mul_le_mul_of_nonneg_right pow64 rp.le).trans_eq (by ring))
  have log:=Real.log_le_log (by positivity) all
  simpa only [Real.log_pow,Nat.cast_ofNat,r] using log

theorem positive_return_runtime {n d st u ticks:ℕ} {δ K C:ℝ} (hn:2≤n) (pos:0<d) (dn:d≤n)
    (hd:0<δ) (hu:δ<1/2) (cpos:0<C)
    (hs:(st:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12)
    (one:d=1 → u=17) (many:2≤d → (u:ℝ)≤3+C*(d:ℝ)^3*(Real.log ((d:ℝ)/(δ/64)))^12)
    (hc:ticks≤6*st+6*u+1000000*(n+1)^3):
    (ticks:ℝ)≤(6*K+9000000+6*4^12*C)*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12:=by
  have nr:(1:ℝ)≤n:=by exact_mod_cast (show 1≤n by omega)
  have nd:(d:ℝ)≤n:=by exact_mod_cast dn
  have n3:1≤(n:ℝ)^3:=one_le_pow₀ nr
  have add:(n:ℝ)+1≤2*(n:ℝ):=by linarith
  have pow:((n:ℝ)+1)^3≤(2*(n:ℝ))^3:=pow_le_pow_left₀ (by positivity) add _
  have overhead:6*17+1000000*((n:ℝ)+1)^3≤9000000*(n:ℝ)^3:=by nlinarith only [pow,n3]
  have lift:=le_mul_of_one_le_right (show 0≤9000000*(n:ℝ)^3 by positivity) (log_factor hn hd hu)
  have gate:(ticks:ℝ)≤6*(st:ℝ)+6*(u:ℝ)+1000000*((n:ℝ)+1)^3:=by exact_mod_cast hc
  have child:(u:ℝ)≤17+(4^12*C)*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12:=by
    by_cases single:d=1
    · rw [one single];push_cast;apply le_add_of_nonneg_right;positivity
    · have hh:=many (by omega)
      obtain ⟨lpos,lu⟩:=child_log_bound hn pos dn hd hu
      have cap:=pow_le_pow_left₀ lpos lu 12
      have d3:=pow_le_pow_left₀ (Nat.cast_nonneg d (α:=ℝ)) nd 3
      calc (u:ℝ) ≤ 3+C*(d:ℝ)^3*(Real.log ((d:ℝ)/(δ/64)))^12:=hh
           _ ≤ 17+C*(n:ℝ)^3*(4*Real.log ((n:ℝ)/δ))^12:=by gcongr <;> norm_num
           _ = _:=by ring
  linarith only [gate,overhead.trans lift,hs,child]

/-- Count the actual shifted-return, spectrum, two basis products and public
four-field suffix; the measured prefix is charged separately. -/
theorem corrected_relative_clock {n d k0 u t v c h k ta tb copy pack:ℕ} (hd:d≤n)
    (ct:t≤6900*(n+1)^3) (cv:v≤19700*(n+1)^3+3) (cc:c≤15*n+14*d+49)
    (ch:h≤100*(n+1)^3+32) (ck:k≤3200*(n+1)^3+1406)
    (cta:ta≤18*d*d+15*d+35) (ctb:tb≤100*(n+1)^3+24)
    (co:copy≤6*NLALiteralInputCopy.length n+17) (cp:pack≤16*(n*n)+11):
    let childTime:=t+1+(3*u+1+(6*words d+21))
    let first:=k0+1+(childTime+1+3*v)+1+(3*c+1+3*h)
    let total:=first+1+(3*k+1+(3*ta+1+3*tb))
    copy+1+2*total+1+pack+1+(6*(2*n+4*(n*n))+16)≤2*k0+6*u+1000000*(n+1)^3:=by
  intro childTime first total
  dsimp only [total,first,childTime,words]
  unfold NLALiteralInputCopy.length at co
  have ds:d*d≤n*n:=Nat.mul_le_mul hd hd
  nlinarith only [ct,cv,cc,ch,ck,cta,ctb,co,cp,hd,ds,Nat.zero_le n,Nat.zero_le (n*n),Nat.zero_le (n^3)]

theorem positive_relative_clock {n d k0 u total:ℕ} {δ C:ℝ} (hn:2≤n) (pos:0<d) (dn:d≤n)
    (hd:0<δ) (hu:δ<1/2) (cpos:0<C)
    (one:d=1 → u=17) (many:2≤d → (u:ℝ)≤3+C*(d:ℝ)^3*(Real.log ((d:ℝ)/(δ/64)))^12)
    (hc:total≤2*k0+6*u+1000000*(n+1)^3):
    (total:ℝ)≤2*k0+(9000000+6*4^12*C)*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12:=by
  have diff:total-2*k0≤6*0+6*u+1000000*(n+1)^3:=by omega
  have overhead:=positive_return_runtime (st:=0) (K:=0) hn pos dn hd hu cpos (by simp) one many diff
  have le:total≤2*k0+(total-2*k0):=by omega
  have re:(total:ℝ)≤2*k0+((total-2*k0:ℕ):ℝ):=by exact_mod_cast le
  simp only [mul_zero,zero_mul,zero_add] at overhead
  linarith only [overhead,re]
end NLARootIndividualReference
end
