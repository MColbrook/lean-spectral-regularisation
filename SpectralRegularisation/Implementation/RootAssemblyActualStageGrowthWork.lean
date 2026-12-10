module

public import SpectralRegularisation.Implementation.RootAssemblyActualPhaseCutoffWork
public import SpectralRegularisation.Implementation.RootAssemblyObservedPublicReturnWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootLiteralFirstSelection NLARootAssemblyFirstStop NLARootAssemblyGridOrigin NLARootAssemblyChildReceiver
  NLARootAssemblyPrivateReturn
open scoped Matrix.Norms.L2Operator BigOperators

def projectorMass {d:ℕ} (o:Output d):ℝ:=∑ i,‖basisProjector o.eigenbasis o.inverseEigenbasis i‖
def inverseGap {d:ℕ} (A:CMatrix d) (o:Output d):ℝ:=1/spectralGap (A+o.perturbation)

/-- Inserting the actual rescan words into the two parent recurrences gives
both sharp, depth-dependent numerical local factors on the physically decoded
public output. No assumption on the mathematical quality of the child is needed here. -/
theorem actual_stage_growth {p:Parameters} {A base:CMatrix p.n} {j time m:ℕ} {b r s par:MachineState}
    (obs:RoundObservation p A base j b r s) (ctl:RoundControls p b)
    (scan:execute secondSelector time {b with pc:=0}=some s) (acc:accelerated p) (flag:s.indices 114016=0)
    (hm:m≤p.n) (e:Fin m ↪ Fin p.n) (child:Output (p.n-m)) (z:ℂ) {out:Output p.n}
    (decoded:out=assembledOutput hm A s par e child z)
    (measured:MeasuredOutput hm A p.delta s par e child z) (factors:MeasuredFactors hm A p.delta s par e child z):
    projectorMass out≤((2:ℝ)^89*(1/p.delta)*(p.L:ℝ)*(p.n:ℝ)^((5-depthExponent p.depth)/2))*projectorMass child ∧
    inverseGap A out≤max ((2:ℝ)^71*(1/p.delta)*Real.sqrt p.L*(p.n:ℝ)^(2-depthExponent p.depth/2))
      (max (inverseGap (childMatrix p.n m par) child/2) (1048576*(p.n:ℝ)/p.delta)):=by
  subst out
  obtain ⟨_,cut,_⟩:=current_retained_reference obs acc flag
  obtain ⟨_,level⟩:=rescan_parameter_words ctl scan
  obtain ⟨mass,sep⟩:=factors
  obtain ⟨hQ,hS⟩:=actual_accelerated_cutoff p acc
  rw [level,cut] at mass
  have pos:0≤projectorMass child:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  refine ⟨mass.trans (mul_le_mul_of_nonneg_right hS pos),?_⟩
  let o:=assembledOutput hm A s par e child z
  obtain ⟨_,inj,_,left,diag,_,_⟩:=measured
  obtain ⟨_,⟨i,j,ne,eq⟩,_⟩:=spectralGap_is_positive_minimum p.order (A+o.perturbation) o.eigenbasis
    o.inverseEigenbasis o.eigenvalues left diag inj
  have pair:=sep i j ne
  rw [cut] at pair
  change 1/spectralGap (A+o.perturbation)≤_
  rw [eq]
  exact pair.trans (max_le_max_right _ hQ)
end NLARootIndividualReference
end
