module

public import SpectralRegularisation.Implementation.RootBatchFirstPhysicalMassWork
public import SpectralRegularisation.Implementation.RootBatchDistinctSignMassWork
public import SpectralRegularisation.Implementation.RootBatchTrueSourceProjectorWork
public import SpectralRegularisation.Implementation.RootBatchTrueProjectorOverlapWork

@[expose] public section

/-! A set of distinct matched eigenvalues receives the nominal overlap
bound for the sign words emitted by the physical batch program. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.Gather
open Matrix WithLp DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLASpectralBounds NLAMatrixVectorNormBridge NLAPolynomialProjectorBounds
  NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

def physicalU (n : ℕ) (a f : MachineState) := storedOutputDirection n f.memory
  (a.indices 31+scaledOutputBase (a.indices 107700) n)
def physicalV (n : ℕ) (a f : MachineState) := storedOutputDirection n f.memory
  (a.indices 31+(scaledOutputBase (a.indices 107700) n+n))

theorem physical_projector_set {n : ℕ} (p : Parameters) (D : SourceData n 1 1) (z : Fin n→ℂ)
    (a f : MachineState) (ready : GatherInput p D z a) (mass : PhysicalMass p D z a f) :
    ∃ S : Finset (Fin n), (a.indices 107700:ℝ)/25 ≤ S.card ∧
      ‖physicalU n a f‖≤1/2 ∧ ‖physicalV n a f‖≤1/2 ∧
      ∀ i∈S, M p<trueRatio D i ∧
        ‖polynomialProjector D.B D.μ i‖/((2:ℝ)^10*n)≤
          ‖projectorOverlap (polynomialProjector D.B D.μ i) (fun j=>physicalU n a f j) (fun j=>physicalV n a f j)‖ := by
  classical
  obtain ⟨dim,len,k,marked,witness,un,vn,count⟩:=mass
  let ids:=fun i=>Fin.cast dim (actualLabel a i len)
  let l:=fun i=>rowVec (sourceLeft D (D.μ (ids i)) 0)
  let r:=fun i=>colVec (sourceRight D (D.μ (ids i)) 0)
  let good:=fun i=> 1/(16*(2^k:ℝ))≤‖inner ℂ (scaledFamily l l i) (physicalU n a f)‖ ∧
    1/(16*(2^k:ℝ))≤‖inner ℂ (scaledFamily r r i) (physicalV n a f)‖
  let S:=(Finset.univ.filter good).image ids
  have inj : Function.Injective ids := (Fin.cast_injective dim).comp (actual_label_injective a len)
  have size := marked_image_card ids inj good
  refine ⟨S,?_,un,vn,?_⟩
  · rw [show (S.card:ℝ)=_ from size]
    exact count
  · intro j hj
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
    have pair:= (Finset.mem_filter.mp hi).2
    have hH : 0<D.H:=by linarith [D.H_large]
    have hH' : D.H⁻¹≤1:=by apply (inv_le_one₀ hH).2;linarith [D.H_large]
    have near : ‖z (ids i)-D.μ (ids i)‖≤D.H⁻¹^(60*n):=by
      calc
        _ ≤ eta p*D.H⁻¹^(100*n) := ready.accuracy _
        _ ≤ D.H⁻¹^(100*n) := mul_le_of_le_one_left (by positivity) (NLARootAdoptionGeometryBridge.eta_le_one p)
        _ ≤ _ := pow_le_pow_of_le_one (inv_nonneg.mpr hH.le) hH' (by omega)
    obtain ⟨fac,xn,yn,cn,prod⟩:=true_source_projector D z (ids i) near
    have realV (j : Fin n) : star (physicalV n a f j)=physicalV n a f j := by simp [physicalV,storedOutputDirection]
    have eq:=transfer_overlap _ _ (physicalU n a f) (physicalV n a f) realV _ _ xn yn cn fac prod
    refine ⟨?_,?_⟩
    · have h:=marked i
      have g:=(ready.scoreBounds (ids i)).2
      change 4*M p < candidateRatio D z (rankOnePick D z) (ids i) at h
      linarith
    · rw [eq]
      apply nominal_mark witness (by have:=D.dimension;omega) _ _ _ (norm_nonneg _)
      · exact pair.2
      · exact pair.1

end NLARootBatch.Gather
end
