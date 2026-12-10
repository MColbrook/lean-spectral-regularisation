module

public import SpectralRegularisation.Implementation.RootAssemblyActualStageGrowthWork
public import SpectralRegularisation.Implementation.RootAssemblyRecursiveDimensionLevelWork
public import SpectralRegularisation.Implementation.RootAssemblyGeneralChildMeasuredWork
public import SpectralRegularisation.Implementation.RootAssemblyParametersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootLiteralFirstSelection NLARootAssemblyFirstStop NLARootAssemblyGridOrigin NLARootAssemblyChildReceiver
  NLARootAssemblyPrivateReturn NLARootAssemblyParameters
open scoped Matrix.Norms.L2Operator BigOperators

theorem level_at_most_paper (p:Parameters):p.L≤paperLog p.n p.delta:=by
  by_contra! h
  have lo:=p.level_minimal (paperLog p.n p.delta) h
  have cover:=(paper_log_bounds p.order p.delta_positive p.delta_half).2.2.1
  have hi:64*(p.n:ℝ)/p.delta≤(2:ℝ)^(paperLog p.n p.delta):=
    (div_le_iff₀ p.delta_positive).mpr (by simpa only [mul_comm p.delta] using cover)
  exact (not_lt_of_ge hi) lo

structure StageEstimate (p:Parameters) (A:CMatrix p.n) (o:Output p.n) {d:ℕ} (H:CMatrix d) (ch:Output d):Prop where
  child_size:d<p.n
  zero_dimension:p.depth=0 → d^1000≤p.n^947
  one_dimension:p.depth=1 → d^50≤p.n^39
  output:ChildOutput A p.delta o
  mass:projectorMass o≤((2:ℝ)^89*(1/p.delta)*(p.L:ℝ)*(p.n:ℝ)^((5-depthExponent p.depth)/2))*projectorMass ch
  gap:inverseGap A o≤max ((2:ℝ)^71*(1/p.delta)*Real.sqrt p.L*(p.n:ℝ)^(2-depthExponent p.depth/2))
      (max (inverseGap H ch/2) (1048576*(p.n:ℝ)/p.delta))

theorem stage_estimate_of_publication {p:Parameters} {A base:CMatrix p.n} {j time m:ℕ} {b r s par:MachineState}
    (obs:RoundObservation p A base j b r s) (ctl:RoundControls p b)
    (scan:execute secondSelector time {b with pc:=0}=some s) (acc:accelerated p) (flag:s.indices 114016=0)
    (hm:m≤p.n) (e:Fin m ↪ Fin p.n) (child:Output (p.n-m)) (z:ℂ) {out:Output p.n}
    (small:p.n-m<p.n) (zero:p.depth=0 → (p.n-m)^1000≤p.n^947) (one:p.depth=1 → (p.n-m)^50≤p.n^39)
    (decoded:out=assembledOutput hm A s par e child z)
    (measured:MeasuredOutput hm A p.delta s par e child z) (factors:MeasuredFactors hm A p.delta s par e child z):
    StageEstimate p A out (childMatrix p.n m par) child:=by
  obtain ⟨mass,gap⟩:=actual_stage_growth obs ctl scan acc flag hm e child z decoded measured factors
  obtain ⟨error,simple,xw,wx,diag,_,_⟩:=measured
  exact ⟨small,zero,one,decoded.symm ▸ ⟨error,simple,xw,wx,diag⟩,mass,gap⟩

theorem pair_inverse_at_most_gap {d:ℕ} (hd:2≤d) {A:CMatrix d} {δ:ℝ} {o:Output d}
    (h:ChildOutput A δ o) (i j:Fin d) (ne:i≠j):
    1/‖o.eigenvalues i-o.eigenvalues j‖≤ inverseGap A o:=by
  obtain ⟨pos,_,lower⟩:=spectralGap_is_positive_minimum hd (A+o.perturbation) o.eigenbasis o.inverseEigenbasis
    o.eigenvalues h.leftInverse h.factorization h.simple
  exact one_div_le_one_div_of_le pos (lower i j ne)
end NLARootIndividualReference
end
