module

public import SpectralRegularisation.Implementation.RootAssemblyFirstStopWork
public import SpectralRegularisation.Implementation.RootAssemblyProjectorSumWork

@[expose] public section

namespace NLARootAssemblyFirstReturn

open DeterministicSpectralRegularisation Matrix NLARootLiteralFirstSelection
open NLARootAssemblyFirstStop NLARootAssemblyProjectorSum NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator BigOperators

/-- A coarse global budget suffices when the first returned basis already
meets the cutoff at every spectral index. -/
theorem all_retained_budget (p : Parameters) (q : ℝ) (h0 : 0 ≤ q)
    (hq : q ≤ (2:ℝ)^25*p.n/p.radius) :
    4*(p.n:ℝ)*q^2 ≤ (2:ℝ)^100*((p.n:ℝ)/p.delta)^(20/3:ℝ) := by
  let N : ℝ := p.n
  let L : ℝ := p.L
  let δ := p.delta
  let r := p.radius
  have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast (show 1 ≤ p.n from (by omega : 1 ≤ 2).trans p.order)
  have hL : 1 ≤ L := by dsimp [L]; exact_mod_cast p.level_positive
  have hd : 0 < δ := p.delta_positive
  have hd1 : δ ≤ 1 := by linarith only [p.delta_half]
  have hr : 0 < r := p.radius_positive
  have hR : 1 ≤ N/δ := (one_le_div hd).2 (hd1.trans hN)
  have hLup : L ≤ 64*N/δ := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p.level_positive)
    have h := p.level_minimal k (by omega)
    have hk2 : k+1 ≤ 2^k := Nat.lt_two_pow_self
    have hkr : ((k+1:ℕ):ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hk2
    change (p.L:ℝ) ≤ _
    rw [hk]
    exact hkr.trans h.le
  have hM : (1:ℝ) ≤ (paperM p.n p.depth:ℝ) := by exact_mod_cast (paperM_bounds p).1
  have hnext : δ^2 * (paperM p.n p.depth:ℝ) < (2*r)^2*((2:ℝ)^40*N^2*L) :=
    (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^40*N^2*L)).mp p.radius_next
  have hd2 : δ^2 ≤ (2:ℝ)^42*N^2*L*r^2 := by
    calc δ^2 ≤ δ^2*(paperM p.n p.depth:ℝ) := le_mul_of_one_le_right (sq_nonneg _) hM
         _ ≤ _ := by apply hnext.le.trans_eq; ring
  have hb : q*r ≤ (2:ℝ)^25*N := (le_div_iff₀ hr).mp hq
  have hsq := pow_le_pow_left₀ (mul_nonneg h0 hr.le) hb 2
  have htotal : q^2 * δ^2 ≤ (2:ℝ)^92*N^4*L := by
    calc
      q^2*δ^2 ≤ q^2*((2:ℝ)^42*N^2*L*r^2) := by gcongr
      _ = (q*r)^2 *((2:ℝ)^42*N^2*L) := by ring
      _ ≤ ((2:ℝ)^25*N)^2 *((2:ℝ)^42*N^2*L) := by gcongr
      _ = _ := by ring
  have htotal' : q^2 ≤ (2:ℝ)^92*N^4*L/δ^2 := (le_div_iff₀ (sq_pos_of_pos hd)).mpr htotal
  have hd3 : δ^3 ≤ 1 := by simpa using pow_le_pow_left₀ hd.le hd1 3
  calc
    4*N*q^2 ≤ 4*N*((2:ℝ)^92*N^4*L/δ^2) := by gcongr
    _ ≤ 4*N*((2:ℝ)^92*N^4*(64*N/δ)/δ^2) := by gcongr
    _ = ((2:ℝ)^100*(N/δ)^6)*δ^3 := by field_simp; ring
    _ ≤ (2:ℝ)^100*(N/δ)^6 := mul_le_of_le_one_right (by positivity) hd3
    _ ≤ (2:ℝ)^100*(N/δ)^(20/3:ℝ) := by
      gcongr
      rw [←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)

/-- Full intrinsic ratio on a first-decision state in which every score
passes. This theorem concerns the same stored matrix and eigenbasis. -/
theorem all_retained_ratio {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program}
    {p : Parameters} {s : MachineState} (h : Result n A δ seed p s) (hn : 2 ≤ n)
    (hAll : ∀ i : Fin n, scoreWord s i ≤ (s.registers 114001)^2) :
    eigenbasisConditionNumber (matrix n s 120001) / spectralGap (matrix n s 120001)
      ≤ (2:ℝ)^100*((n:ℝ)/δ)^(20/3:ℝ) := by
  let q := s.registers 114001
  let X := matrix n s 120002
  let W := matrix n s 120003
  let B := matrix n s 120001
  let l := nodes n s
  have hr := p.radius_positive
  have hN : (1:ℝ) ≤ (p.n:ℝ) := by exact_mod_cast (show 1 ≤ p.n from (by omega : 1 ≤ 2).trans p.order)
  have hq : 0 ≤ q := by
    change _ ≤ s.registers 114001
    rw [h.threshold]
    split_ifs <;> dsimp [Qterm,Q,M] <;> positivity
  have hupper : q ≤ (2:ℝ)^25*p.n/p.radius := by
    change s.registers 114001 ≤ _
    rw [h.threshold]
    split_ifs
    · dsimp [Qterm]
      gcongr
      linarith
    · dsimp [Q,M]
      apply le_of_eq; ring
  have hm : eigenbasisConditionNumber B ≤ 4*(n:ℝ)*q := by
    apply (conditionNumber_le_sum_projector_norms B X W l h.reference.inverse.1 h.reference.inverse.2 h.reference.diagonalization).trans
    calc
      (∑ i, ‖basisProjector X W i‖) ≤ ∑ _i : Fin n, q*4 := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨_,hfour,_,hproj,_⟩ := retained_cutoff h hn i (hAll i)
        exact hproj.trans (mul_le_mul_of_nonneg_left hfour hq)
      _ = 4*(n:ℝ)*q := by simp; ring
  obtain ⟨hg,⟨i,j,hij,heq⟩,_⟩ := spectralGap_is_positive_minimum hn B X W l h.reference.inverse.2 h.reference.diagonalization h.reference.injective
  obtain ⟨_,_,hpairs,_,hone⟩ := retained_cutoff h hn i (hAll i)
  have hsep := hpairs j hij
  rw [dist_eq_norm] at hsep
  have hi : 1/spectralGap B ≤ q := (div_le_iff₀ hg).mpr (by rw [heq]; exact hone.trans (mul_le_mul_of_nonneg_left hsep hq))
  have bound := all_retained_budget p q hq hupper
  rw [h.parameter_n,h.parameter_delta] at bound
  calc
    eigenbasisConditionNumber B / spectralGap B = eigenbasisConditionNumber B * (1/spectralGap B) := by ring
    _ ≤ (4*(n:ℝ)*q)*q := mul_le_mul hm hi (by positivity) (by positivity)
    _ = 4*(n:ℝ)*q^2 := by ring
    _ ≤ _ := bound

/-- The state reached by the actual first-decision program satisfies all seven
quantitative manuscript output predicates when its violation count vanishes.
The output coordinates here are the first-decision cache slots. -/
theorem first_return_on_zero_bad :
    ∃ (code : Program) (K : ℝ), 0 < K ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ A : CMatrix n, ‖A‖ ≤ 1 → ∀ δ : ℝ, 0 < δ → δ < 1/2 →
        ∃ (ticks : ℕ) (s : MachineState), execute code ticks (initialState n A δ) = some s ∧
          Halted code s ∧ (ticks:ℝ) ≤ K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12 ∧
          ((s.indices 114013=0 ∨ (n<1048576 ∧ s.indices 120190=0)) →
            CorrectOutput A δ ((2:ℝ)^100)
              ⟨matrix n s 120001-A,nodes n s,matrix n s 120002,matrix n s 120003⟩) := by
  obtain ⟨seed,code,K,_,hK,run⟩ := exists_verified_literal_first_selection
  refine ⟨code,K,hK,?_⟩
  intro n hn A hA δ hd hh
  obtain ⟨ticks,_,s,p,he,halt,result,_,_,hclock⟩ := run n A δ hn hd hh hA
  refine ⟨ticks,s,he,halt,hclock,?_⟩
  intro hb
  have every (i : Fin n) : scoreWord s i ≤ (s.registers 114001)^2 := by
    unfold scoreWord
    rw [(result.selector_words i).2.1,Complex.ofReal_re]
    rcases hb with zero | ⟨hs,hf⟩
    · exact bad_zero_all s (result.bad.symm.trans zero) i (result.reference.dimension ▸ i.isLt)
    · rw [result.threshold]
      simpa [hs] using result.terminal_return hs hf i
  have ratio := all_retained_ratio result hn every
  have positive := spectralGap_is_positive_minimum hn _ _ _ _ result.reference.inverse.2
    result.reference.diagonalization result.reference.injective
  have ha : A + (matrix n s 120001 - A) = matrix n s 120001 := by abel
  change ‖matrix n s 120001-A‖ < δ ∧ _ ∧ _ ∧ _ ∧ A+(matrix n s 120001-A)=_ ∧
    0<spectralGap (A+(matrix n s 120001-A)) ∧ _ ≤ _
  rw [ha]
  exact ⟨lt_trans result.reference.error (by linarith),result.reference.injective,
    result.reference.inverse.1,result.reference.inverse.2,result.reference.diagonalization,positive.1,ratio⟩

end NLARootAssemblyFirstReturn
