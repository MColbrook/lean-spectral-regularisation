module

public import SpectralRegularisation.Implementation.RootBatchWeightedReferenceErrorsWork

@[expose] public section

/-! Source constants and the distinct marked set for approximate
reference directions, once their two reconstruction errors are known. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate
  NLAResolventVectorAccuracy NLASpectralBounds NLAPolynomialProjectorBounds NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

def signEps (n L : ℕ) : ℝ := 1/((2:ℝ)^40*(n:ℝ)^6*(1+(L:ℝ))^2)

theorem signEps_scale (n L : ℕ) (hn : 1≤n) :
    signEps n L≤1/((2:ℝ)^13*n) ∧ signEps n L≤1/2 := by
  have one : (1:ℝ)≤n:=by exact_mod_cast hn
  have npos : (0:ℝ)<n:=by linarith
  have Lb : (1:ℝ)≤(1+(L:ℝ))^2:=by nlinarith only [Nat.cast_nonneg (α:=ℝ) L,sq_nonneg (L:ℝ)]
  have pow : (n:ℝ)≤(n:ℝ)^6:=by simpa only [pow_one] using pow_le_pow_right₀ one (show 1≤6 by decide)
  have increase : (2:ℝ)^13*(n:ℝ)≤(2:ℝ)^40*(n:ℝ)^6:=by
    norm_num
    linarith
  have big : (2:ℝ)^13*(n:ℝ)≤(2:ℝ)^40*(n:ℝ)^6*(1+(L:ℝ))^2:=
    increase.trans (le_mul_of_one_le_right (by positivity) Lb)
  unfold signEps
  refine ⟨one_div_le_one_div_of_le (by positivity) big,one_div_le_one_div_of_le (by norm_num) ?_⟩
  apply le_trans _ big
  norm_num;linarith

theorem physical_realised_set {n : ℕ} (p : Parameters) (D : SourceData n 1 1) (z : Fin n→ℂ)
    (a f : MachineState) (data : GatherInput p D z a) (mass : PhysicalMass p D z a f)
    (u v : EuclideanSpace ℂ (Fin n)) (left : ‖physicalU n a f-u‖≤signEps n p.L)
    (right : ‖physicalV n a f-v‖≤signEps n p.L) :
    ∃ S : Finset (Fin n), (a.indices 107700:ℝ)/25 ≤ S.card ∧ ‖u‖≤1 ∧ ‖v‖≤1 ∧
      ∀ i∈S, M p<trueRatio D i ∧ ‖polynomialProjector D.B D.μ i‖/((2:ℝ)^13*n)≤
        ‖projectorOverlap (polynomialProjector D.B D.μ i) (fun j=>u j) (fun j=>v j)‖ := by
  obtain ⟨S,hS,un,vn,marks⟩:=physical_projector_set p D z a f data mass
  have hn : 1≤n:=by have:=D.dimension;omega
  obtain ⟨small,half⟩:=signEps_scale n p.L hn
  have du:=norm_sub_norm_le u (physicalU n a f)
  have dv:=norm_sub_norm_le v (physicalV n a f)
  rw [norm_sub_rev] at du dv
  have un' : ‖u‖≤1:=by linarith
  have vn' : ‖v‖≤1:=by linarith
  refine ⟨S,hS,un',vn',?_⟩
  intro i hi
  obtain ⟨flag,mark⟩:=marks i hi
  exact ⟨flag,evaluation_margin hn _ u v _ _ _ left right un' (by linarith) small mark⟩

end NLARootBatch.Gather
end
