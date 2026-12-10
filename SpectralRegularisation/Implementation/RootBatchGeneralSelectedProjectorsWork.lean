module

public import SpectralRegularisation.Implementation.RootBatchGeneralSelectedMassWork
public import SpectralRegularisation.Implementation.RootBatchPhysicalSignedGainWork

@[expose] public section

/-! A set of distinct selected labels with the overlap and cardinal
bounds at arbitrary retained reference-factor widths. Only the m selected
cofactor rows and columns are passed to the sign routine. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.Gather
open Matrix WithLp DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLASpectralBounds NLAMatrixVectorNormBridge NLAPolynomialProjectorBounds NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

theorem general_projector_set {n m k r s : ℕ} (p : Parameters) (D : SourceData n r s) (z : Fin n→ℂ)
    (pick : Selected D z) (ids : Fin m→Fin n) (inj : Function.Injective ids)
    (near : ∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*n)) (score : Fin n→ℝ)
    (flags : ∀ j,4*M p<score (ids j)) (upper : ∀ j,score (ids j)≤4*trueRatio D (ids j))
    (mem : ℕ→ℝ) (sig : ComputedSignDirections true (fun _ : Fin m=>(1:ℝ))
      (fun j i=>sourceLeft D (z (ids i)) (pick.lr (ids i)) 0 j)
      (fun j i=>sourceRight D (z (ids i)) (pick.rc (ids i)) j 0) mem k) :
    let U:=storedOutputDirection n mem (scaledOutputBase m n)
    let V:=storedOutputDirection n mem (scaledOutputBase m n+n)
    ∃ S : Finset (Fin n),(m:ℝ)/25≤S.card ∧ ‖U‖≤1/2 ∧ ‖V‖≤1/2 ∧
      ∀ i∈S,M p<trueRatio D i ∧ ‖polynomialProjector D.B D.μ i‖/((2:ℝ)^10*n)≤
        ‖projectorOverlap (polynomialProjector D.B D.μ i) (fun j=>U j) (fun j=>V j)‖ := by
  classical
  intro U V
  let l:=fun i=>rowVec (sourceLeft D (D.μ (ids i)) (pick.lr (ids i)))
  let r:=fun i=>colVec (sourceRight D (D.μ (ids i)) (pick.rc (ids i)))
  let good:=fun i=>1/(16*(2^k:ℝ))≤‖inner ℂ (scaledFamily l l i) U‖ ∧
    1/(16*(2^k:ℝ))≤‖inner ℂ (scaledFamily r r i) V‖
  let S:=(Finset.univ.filter good).image ids
  have ct:=selected_mass_at_true_nodes D z pick ids near mem sig
  refine ⟨S,?_,by simpa [U] using sig.normLeft,by simpa [V] using sig.normRight,?_⟩
  · rw [show (S.card:ℝ)=_ from marked_image_card ids inj good];exact ct
  · intro j hj;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
    have pair:=(Finset.mem_filter.mp hi).2
    obtain ⟨fac,xn,yn,cn,prod⟩:=selected_source_projector D z pick (ids i) (near _)
    have realV (j : Fin n) : star (V j)=V j:=by simp [V,storedOutputDirection]
    have eq:=transfer_overlap _ _ U V realV _ _ xn yn cn fac prod
    refine ⟨by linarith [flags i,upper i],?_⟩
    rw [eq]
    exact nominal_mark sig.witness (by have:=D.dimension;omega) _ _ _ (norm_nonneg _) pair.2 pair.1

end NLARootBatch.Gather
end
