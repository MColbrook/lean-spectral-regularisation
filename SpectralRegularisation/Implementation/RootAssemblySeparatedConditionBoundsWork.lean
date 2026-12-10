module


public import SpectralRegularisation.Implementation.RootAssemblyLiteralFlatOutputWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace NLARootAssemblyGridOrigin
open Matrix DeterministicSpectralRegularisation NLARootAssemblyRetainedCoordinates NLARootAssemblyBasisProjectors
  NLARootAssemblyChildReceiver
open scoped Matrix.Norms.L2Operator BigOperators

/-- The two separate quantities consumed by the manuscript's three-level
recursion, for the current output and the actual child output. -/
def MeasuredFactors {n m:ℕ} (hm:m≤n) (A:CMatrix n) (δ:ℝ) (s par:MachineState)
    (e:Fin m ↪ Fin n) (child:Output (n-m)) (z:ℂ):Prop:=
  let o:=assembledOutput hm A s par e child z
  let Q:=s.registers 114001
  let L:=s.indices 91010
  (∑ i,‖basisProjector o.eigenbasis o.inverseEigenbasis i‖)≤
    262144*Q*Real.sqrt ((n:ℝ)*L)*∑ j,‖basisProjector child.eigenbasis child.inverseEigenbasis j‖ ∧
  ∀ i j,i≠j → 1/‖o.eigenvalues i-o.eigenvalues j‖≤max Q (max ((1/spectralGap (childMatrix n m par+child.perturbation))/2) (1048576*n/δ))

theorem flat_factors {n:ℕ} {I:Type} [Fintype I] [DecidableEq I] (q:I ≃ Fin n) (A:CMatrix n)
    (M X W:Matrix I I ℂ) (v:I→ℂ) (cap gap:ℝ)
    (mass:(∑ i,‖P X W i‖)≤cap) (pairs:∀ i j,i≠j → 1/‖v i-v j‖≤gap):
    let o:=flatOutput q A M X W v
    (∑ i,‖basisProjector o.eigenbasis o.inverseEigenbasis i‖)≤cap ∧
    ∀ i j,i≠j → 1/‖o.eigenvalues i-o.eigenvalues j‖≤gap:=by
  intro o
  have each (i:Fin n):‖basisProjector o.eigenbasis o.inverseEigenbasis i‖=‖P X W (q.symm i)‖:=by
    rw [←P_fin]
    exact norm_reindex q.symm (P X W (q.symm i))
  refine ⟨?_,fun i j ne=>pairs _ _ (q.symm.injective.ne ne)⟩
  simp_rw [each]
  exact ((q.symm.sum_comp fun i=>‖P X W i‖)).le.trans mass

theorem measured_factors {n m:ℕ} (hm:m≤n) (A:CMatrix n) (δ:ℝ) (s par:MachineState)
    (e:Fin m ↪ Fin n) (child:Output (n-m)) (z:ℂ)
    (actual:ActualAssembly hm A δ s par e child z):MeasuredFactors hm A δ s par e child z:=by
  obtain ⟨_,_,_,_,_,pairs,mass⟩:=actual
  unfold MeasuredFactors
  have childEq:(∑ j,‖P child.eigenbasis child.inverseEigenbasis j‖)=(∑ j,‖basisProjector child.eigenbasis child.inverseEigenbasis j‖):=by simp only [P_fin]
  rw [childEq] at mass
  exact flat_factors (cut hm) A _ _ _ _ _ _ mass pairs

end NLARootAssemblyGridOrigin
end
