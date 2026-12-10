module

public import SpectralRegularisation.Implementation.RootAssemblyLiteralDepthZeroEntryWork
public import SpectralRegularisation.Implementation.RootAssemblyDecodedStageEstimateWork
public import SpectralRegularisation.Implementation.RootCubicMainLogRateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootDepthZero
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootTerminalContinuation NLARootTerminalCompact NLARootAssemblyParameters NLARootDepthOne
  NLARootCubicMainLogRate NLARootGlobalExponentBudget
open scoped Matrix.Norms.L2Operator

theorem actual_parameter_level (p:Parameters) : (p.L:ℝ)≤logBudget ((p.n:ℝ)/p.delta):=by
  have floor:(p.L:ℝ)≤paperLog p.n p.delta:=by exact_mod_cast level_at_most_paper p
  exact floor.trans (paper_log_bounds p.order p.delta_positive p.delta_half).2.2.2

def rootSeedTariff (n L:ℕ):ℕ:=4*squareWords n+12*compactEnd n+10000*(n+1)+200*(L+1)+135

theorem seed_tariff {n L:ℕ} (positive:1≤L):rootSeedTariff n L≤20000*(n+1)^3*L^12:=by
  have hp:1≤L^12:=Nat.succ_le_of_lt (pow_pos (by omega:0<L) 12)
  have hpow:L≤L^12:=by simpa only [pow_one] using (Nat.pow_le_pow_right positive (by decide:1≤12))
  have base:4*squareWords n+12*compactEnd n+10000*(n+1)+135≤15000*(n+1)^3:=by
    unfold compactEnd squareWords vectorWords
    nlinarith only [Nat.zero_le n,Nat.zero_le (n^2),Nat.zero_le (n^3)]
  have main:15000*(n+1)^3≤15000*(n+1)^3*L^12:=Nat.le_mul_of_pos_right _ (by omega)
  have level:L^12≤(n+1)^3*L^12:=Nat.le_mul_of_pos_left _ (pow_pos (by omega:0<n+1) _)
  unfold rootSeedTariff
  nlinarith only [base,main,level,hpow,positive]

theorem seed_tariff_cubic (p:Parameters): (rootSeedTariff p.n p.L:ℝ)≤
    mainLogCoefficient 20000 12*(p.n:ℝ)^3*(Real.log ((p.n:ℝ)/p.delta))^12:=by
  have cap:=(Nat.cast_le (α:=ℝ)).mpr (seed_tariff (n:=p.n) p.level_positive)
  push_cast at cap
  apply cap.trans (le_trans ?_ (cubic_log_conversion 20000 12 p.n p.delta (by norm_num) p.order p.delta_positive (by linarith only [p.delta_half])))
  gcongr
  exact actual_parameter_level p

/-- The ordinary flag-free initialization at either accelerated depth is
already priced in the original input logarithm. Its actual stored p has
the exact manuscript dyadic-level upper bound. -/
theorem ordinary_accelerated_seed (depth:ℕ) (mode:depth≤1):
    ∃ (entry:Program) (K:ℝ),0<K ∧ ∀ (n:ℕ) (A:CMatrix n) (δ:ℝ),2^20≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
    ∃ (p:Parameters) (dim:p.n=n) (base:CMatrix p.n) (ticks:ℕ) (f:MachineState),
      p.depth=depth ∧ p.delta=δ ∧ execute entry ticks (initialState n A δ)=some f ∧ Halted entry f ∧
      StoredRound p (cast (congrArg CMatrix dim.symm) A) base 0 f ∧ RoundControls p f ∧ Layout p.n f ∧
      (p.L:ℝ)≤logBudget ((n:ℝ)/δ) ∧ (ticks:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12:=by
  have both:∃ (entry:Program) (K:ℝ),0<K ∧ ∀ (n:ℕ) (A:CMatrix n) (δ:ℝ),2^20≤n → ‖A‖≤1 → 0<δ → δ<1/2 →
      ∃ (p:Parameters) (dim:p.n=n) (base:CMatrix p.n) (ticks:ℕ) (f:MachineState),
      p.depth=depth ∧ p.delta=δ ∧ execute entry ticks (initialState n A δ)=some f ∧ Halted entry f ∧
      StoredRound p (cast (congrArg CMatrix dim.symm) A) base 0 f ∧ RoundControls p f ∧ Layout p.n f ∧
      (ticks:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12+(rootSeedTariff n p.L:ℝ):=by
    by_cases zero:depth=0
    · obtain ⟨entry,K,hK,run⟩:=literal_depth_zero_entry
      refine ⟨entry,K,hK,?_⟩
      intro n A δ large normA pos half
      obtain ⟨p,dim,base,t,f,dp,dt,ex,hh,st,cc,la,cost⟩:=run n A δ (by omega) normA pos half
      exact ⟨p,dim,base,t,f,dp.trans zero.symm,dt,ex,hh,st,cc,la,cost.trans (add_le_add le_rfl
        ((Nat.cast_le (α:=ℝ)).mpr (show 4*squareWords n+12*compactEnd n+135≤rootSeedTariff n p.L by unfold rootSeedTariff;omega)))⟩
    · have one:depth=1:=by omega
      obtain ⟨entry,K,hK,run⟩:=literal_depth_one_entry
      refine ⟨entry,K,hK,?_⟩
      intro n A δ large normA pos half
      obtain ⟨p,dim,base,t,f,dp,dt,ex,hh,st,cc,la,_,cost⟩:=run n A δ large normA pos half
      exact ⟨p,dim,base,t,f,dp.trans one.symm,dt,ex,hh,st,cc,la,cost.trans (add_le_add le_rfl
        ((Nat.cast_le (α:=ℝ)).mpr (show 4*squareWords n+12*compactEnd n+10000*(n+1)+200*(p.L+1)+130≤rootSeedTariff n p.L by unfold rootSeedTariff;omega)))⟩
  obtain ⟨entry,K,hK,run⟩:=both
  have pos:=main_log_coefficient_positive 20000 12 (by norm_num)
  refine ⟨entry,K+mainLogCoefficient 20000 12,by positivity,?_⟩
  intro n A δ large normA hd half
  obtain ⟨p,dim,base,t,f,dp,dt,ex,hh,st,cc,la,cost⟩:=run n A δ large normA hd half
  subst n
  subst δ
  refine ⟨p,rfl,base,t,f,dp,rfl,ex,hh,st,cc,la,actual_parameter_level p,?_⟩
  have cap:=seed_tariff_cubic p
  linarith only [cost,cap]
end NLARootDepthZero
end
