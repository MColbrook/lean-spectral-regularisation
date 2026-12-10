module

public import SpectralRegularisation.Implementation.RootBatchPhysicalUnitSignsWork

@[expose] public section

/-! Interpret a sign run on raw candidates using the norm of each true
vector solely in the proof. Relative source-vector error then becomes
the absolute unit-vector tolerance without any machine square root. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation
open scoped BigOperators

def scaledFamily {m n : ℕ} (raw truth : Fin m→EuclideanSpace ℂ (Fin n)) (i : Fin m) :
    EuclideanSpace ℂ (Fin n) := ((‖truth i‖⁻¹:ℝ):ℂ) • raw i

theorem scaled_unit {m n : ℕ} (truth : Fin m→EuclideanSpace ℂ (Fin n))
    (nz : ∀ i,truth i≠0) (i : Fin m) : ‖scaledFamily truth truth i‖=1 := by
  have pos:=norm_pos_iff.mpr (nz i)
  simp only [scaledFamily,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos)]
  exact inv_mul_cancel₀ pos.ne'

theorem scaled_error {m n : ℕ} (raw truth : Fin m→EuclideanSpace ℂ (Fin n))
    (nz : ∀ i,truth i≠0) (tol : ℝ) (close : ∀ i,‖raw i-truth i‖≤tol*‖truth i‖) (i : Fin m) :
    ‖scaledFamily raw truth i-scaledFamily truth truth i‖≤tol := by
  have pos:=norm_pos_iff.mpr (nz i)
  simp only [scaledFamily,←smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos)]
  calc
    _ ≤ ‖truth i‖⁻¹*(tol*‖truth i‖):=mul_le_mul_of_nonneg_left (close i) (inv_pos.mpr pos).le
    _ = tol:=by field_simp

theorem normalized_computed {m n k : ℕ} (rawL rawR truthL truthR : Fin m→EuclideanSpace ℂ (Fin n))
    (mem : ℕ→ℝ) (h : ComputedSignDirections true (fun _ : Fin m=>(1:ℝ))
      (fun j i=>star (rawL i j)) (fun j i=>star (rawR i j)) mem k) :
    ComputedSignDirections true (fun _ : Fin m=>(1:ℝ))
      (fun j i=>star (scaledFamily rawL truthL i j)) (fun j i=>star (scaledFamily rawR truthR i j)) mem k := by
  have hh:=rescale_stored_signs _ _ (fun i=>(‖truthL i‖⁻¹:ℂ)) (fun i=>(‖truthR i‖⁻¹:ℂ)) mem h
  simpa [scaledFamily,PiLp.smul_apply,smul_eq_mul,mul_comm] using hh

theorem paired_actual_mass {m n k : ℕ} (hn : 1≤n) (rawL rawR truthL truthR : Fin m→EuclideanSpace ℂ (Fin n))
    (mem : ℕ→ℝ) (h : ComputedSignDirections true (fun _ : Fin m=>(1:ℝ))
      (fun j i=>star (rawL i j)) (fun j i=>star (rawR i j)) mem k)
    (lnz : ∀ i,truthL i≠0) (rnz : ∀ i,truthR i≠0)
    (lc : ∀ i,‖rawL i-truthL i‖≤(1/(100*(n:ℝ)^2))*‖truthL i‖)
    (rc : ∀ i,‖rawR i-truthR i‖≤(1/(100*(n:ℝ)^2))*‖truthR i‖) :
    (m:ℝ)/25≤∑ i : Fin m,if
      1/(16*(2^k:ℝ))≤‖inner ℂ (scaledFamily truthL truthL i) (storedOutputDirection n mem (scaledOutputBase m n))‖ ∧
      1/(16*(2^k:ℝ))≤‖inner ℂ (scaledFamily truthR truthR i) (storedOutputDirection n mem (scaledOutputBase m n+n))‖
      then (1:ℝ) else 0 := by
  classical
  let left:=scaledFamily rawL truthL
  let right:=scaledFamily rawR truthR
  have cs:=normalized_computed rawL rawR truthL truthR mem h
  have outL : storedOutputDirection n mem (scaledOutputBase m n)=
      scaledListSignDirection (storedMemorySignList n mem (twoPassLeftBase m n)) (2*(2^k:ℝ)):=by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      storedScaledPair_left_eq_list m n (2*2^k) mem cs.scaled cs.leftSigns
  have outR : storedOutputDirection n mem (scaledOutputBase m n+n)=
      scaledListSignDirection (storedMemorySignList n mem (outerSignBase m n)) (2*(2^k:ℝ)):=by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      storedScaledPair_right_eq_list m n (2*2^k) mem cs.scaled cs.rightSigns
  have mass : (m:ℝ)/25≤∑ i : Fin m,if observedStoredGood left mem (twoPassLeftBase m n) i ∧
      observedStoredGood right mem (outerSignBase m n) i then (1:ℝ) else 0:=by
    simpa [left,right,observedStoredGood] using cs.retained
  refine mass.trans (Finset.sum_le_sum (fun i _=>?_))
  by_cases good : observedStoredGood left mem (twoPassLeftBase m n) i ∧ observedStoredGood right mem (outerSignBase m n) i
  · have lunit:=scaled_unit truthL lnz i
    have runit:=scaled_unit truthR rnz i
    have dl : ‖left i-(1:ℂ) • scaledFamily truthL truthL i‖≤1/(100*(n:ℝ)^2):=by simpa [left] using scaled_error rawL truthL lnz _ lc i
    have dr : ‖right i-(1:ℂ) • scaledFamily truthR truthR i‖≤1/(100*(n:ℝ)^2):=by simpa [right] using scaled_error rawR truthR rnz _ rc i
    have n1 : (1:ℝ)≤n:=by exact_mod_cast hn
    have small : (1/(100*(n:ℝ)^2):ℝ)<1:=by apply (div_lt_one (by positivity)).2;nlinarith [sq_nonneg ((n:ℝ)-1)]
    have ol:=stored_observed_actual_overlap hn left mem _ _ k cs.witness cs.leftSigns outL i _ 1 lunit (by simp) dl
      (observed_sign_energy_pos_from_phase left i _ 1 _ lunit (by simp) dl small) good.1
    have orr:=stored_observed_actual_overlap hn right mem _ _ k cs.witness cs.rightSigns outR i _ 1 runit (by simp) dr
      (observed_sign_energy_pos_from_phase right i _ 1 _ runit (by simp) dr small) good.2
    simp only [ite_eq_left good,ite_eq_left (And.intro ol orr),le_refl]
  · simp only [ite_eq_right good];split_ifs <;> norm_num

end NLARootBatch
end
