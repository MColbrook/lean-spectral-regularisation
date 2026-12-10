module

public import SpectralRegularisation.Implementation.RootBatchGeneralSelectedMassWork
public import SpectralRegularisation.Implementation.RootBatchPhysicalSignedGainWork

@[expose] public section

/-! The sign computation may use normalized reconstructed direction words.
It suffices that each reconstructed direction is within 1/(100 n²) of
the corresponding unit eigendirection up to a complex phase. The overlap
and cardinal estimates concern the actual projectors at the matched roots.
This proof reuses general_projector_set and computed_sign_directions_observed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.Gather
open Matrix WithLp DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLASpectralBounds NLAMatrixVectorNormBridge NLAPolynomialProjectorBounds NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

def trueRows {n m r s : ℕ} (D : SourceData n r s) (z : Fin n→ℂ) (pick : Selected D z) (ids : Fin m→Fin n) :=
  fun i=>rowVec (sourceLeft D (D.μ (ids i)) (pick.lr (ids i)))

def trueCols {n m r s : ℕ} (D : SourceData n r s) (z : Fin n→ℂ) (pick : Selected D z) (ids : Fin m→Fin n) :=
  fun i=>colVec (sourceRight D (D.μ (ids i)) (pick.rc (ids i)))

def phaseAccurate {n m : ℕ} (observed truth : Fin m→EuclideanSpace ℂ (Fin n)) : Prop :=
  ∀ i, ∃ θ : ℂ, ‖θ‖=1 ∧ ‖observed i-θ • scaledFamily truth truth i‖≤1/(100*(n:ℝ)^2)

theorem measured_energy {m n : ℕ} (hn : 1≤n) (observed truth : Fin m→EuclideanSpace ℂ (Fin n))
    (nz : ∀ i,truth i≠0) (close : phaseAccurate observed truth) (i : Fin m) :
    0<signEnergy (observedSignCoefficients observed) i := by
  obtain ⟨θ,unitθ,err⟩:=close i
  have hnR : (1:ℝ)≤n:=by exact_mod_cast hn
  have small : (1/(100*(n:ℝ)^2):ℝ)<1:=by apply (div_lt_one (by positivity)).2;nlinarith [sq_nonneg ((n:ℝ)-1)]
  exact observed_sign_energy_pos_from_phase _ i _ θ _ (scaled_unit truth nz i) unitθ err small

theorem true_entries_nonzero {n m r s : ℕ} (D : SourceData n r s) (z : Fin n→ℂ) (pick : Selected D z) (ids : Fin m→Fin n)
    (near : ∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*n)) :
    (∀ i,trueRows D z pick ids i≠0) ∧ (∀ i,trueCols D z pick ids i≠0) := by
  have ev (i : Fin m):=selected_true_eigenvectors D (ids i) (z (ids i)) (near _) (pick.rr (ids i)) (pick.rc (ids i)) (pick.lr (ids i)) (pick.lc (ids i))
    (pick.rightMax (ids i)) (pick.leftMax (ids i))
  constructor
  · intro i
    apply norm_pos_iff.mp
    exact (row_norm _).symm ▸ norm_pos_iff.mpr (ev i).2.1
  · intro i
    apply norm_pos_iff.mp
    exact (col_norm _).symm ▸ norm_pos_iff.mpr (ev i).1

theorem approx_projector_set {n m k r s : ℕ} (p : Parameters) (D : SourceData n r s) (z : Fin n→ℂ)
    (pick : Selected D z) (ids : Fin m→Fin n) (inj : Function.Injective ids)
    (near : ∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*n)) (score : Fin n→ℝ)
    (flags : ∀ j,4*M p<score (ids j)) (upper : ∀ j,score (ids j)≤4*trueRatio D (ids j))
    (left right : Fin m→EuclideanSpace ℂ (Fin n))
    (lc : phaseAccurate left (trueRows D z pick ids)) (rc : phaseAccurate right (trueCols D z pick ids))
    (mem : ℕ→ℝ) (sig : ComputedSignDirections true (fun _ : Fin m=>(1:ℝ))
      (fun j i=>star (left i j)) (fun j i=>star (right i j)) mem k) :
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
  obtain ⟨ln,rn⟩:=true_entries_nonzero D z pick ids near
  have hn : 1≤n:=by have:=D.dimension;omega
  have obs:=computed_sign_directions_observed hn left right mem k (measured_energy hn left l ln lc) (measured_energy hn right r rn rc) sig
  have ct:=obs.worksForActualFamilies (scaledFamily l l) (scaledFamily r r) (scaled_unit l ln) (scaled_unit r rn) lc rc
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

