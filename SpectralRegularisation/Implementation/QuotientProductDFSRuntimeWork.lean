module

public import SpectralRegularisation.Implementation.QuotientProductDFSClockWork
public import SpectralRegularisation.Implementation.RootQuotientFFTRawComplexityWork
public import SpectralRegularisation.Implementation.RootQuotientTraversalAggregationWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSRuntime
open NLAQuotientProductDFSClock NLAQuotientProductBFSShape
open NLARootQuotientTraversalCost

theorem workClock_bound_real (h : ℕ) :
    (workClock h : ℝ) ≤ (6*localConstant : ℕ)*(2:ℝ)^h*((h+1:ℕ):ℝ)^3 := by
 apply NLARootQuotientFFTRawComplexity.capacity_log_cube_bound
   (fun h=>(workClock h:ℝ)) (localConstant:ℝ) ((6*localConstant:ℕ):ℝ)
 · positivity
 · norm_cast
 · intro h hh
   have hmax : 1 ≤ (max 1 (h-2))^3 := by
    have hp : 0<(max 1 (h-2))^3:=pow_pos (by omega) _
    omega
   have hbase : workClock h ≤ 6*localConstant*2^h*(max 1 (h-2))^3 := by
    rw [workClock_base h hh]
    have h6 : h+1 ≤ 6:=by omega
    have hm:=Nat.mul_le_mul_left (localConstant*2^h) h6
    have hm2:=Nat.mul_le_mul_left (6*localConstant*2^h) hmax
    simp only [Nat.mul_one] at hm2
    nlinarith only [hm,hm2]
   exact_mod_cast hbase
 · intro h hh
   have heq:=congrArg (fun n : ℕ=>(n:ℝ)) (workClock_step h hh)
   apply le_of_eq
   simpa only [transformLength_eq,nextExponent_eq,Nat.cast_add,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat] using heq

theorem workClock_bound (h : ℕ) :
    workClock h ≤ 6*localConstant*2^h*(h+1)^3 := by
 exact_mod_cast workClock_bound_real h

theorem nodeBudget_root_bound (h : ℕ) :
    nodeBudget h h ≤ (6*localConstant+12)*2^h*(h+1)^3 := by
 have hw:=workClock_bound h
 have hpop:=pop_envelope_bound h
 have hsub:=Nat.mul_le_mul_left (6*(h+1)) (Nat.sub_le (totalNodes h) 1)
 unfold nodeBudget
 calc
  _ ≤ 6*localConstant*2^h*(h+1)^3+12*2^h*(h+1)^3 :=
   Nat.add_le_add hw (hsub.trans hpop)
  _ = _ := by ring

theorem rootClock_bound (h : ℕ) :
    nodeBudget h h+20 ≤ (6*localConstant+32)*2^h*(h+1)^3 := by
 have hn : 1 ≤ 2^h*(h+1)^3:=by
  have hp : 0<2^h*(h+1)^3:=Nat.mul_pos (pow_pos (by decide) h) (pow_pos (by omega) _)
  omega
 have hb:=nodeBudget_root_bound h
 nlinarith only [hn,hb]

end NLAQuotientProductDFSRuntime
