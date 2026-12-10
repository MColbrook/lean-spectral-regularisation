module

public import SpectralRegularisation.Implementation.RootBatchPhysicalRatioWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorFrontRootWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorGapMathWork

@[expose] public section

/-! Euclidean gap, exact squared-score threshold and number of marked labels
for the charged raw selector. Its starting state may use any cofactor ranks. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLASpectralBounds NLAIndividualReferenceSelector
open scoped Matrix.Norms.L2Operator

theorem raw_gap_eq_square {n : ℕ} (hn : 2≤n) (mem : ℕ→ℝ) (src : ℕ) (z : Fin n→ℂ)
    (words : ∀ i : Fin n,NLAPolynomialDegree.readComplex mem src i.val=z i)
    (inj : Function.Injective z) (i : Fin n) :
    gapSq n mem src i.val=nearestGap z i^2 := by
  obtain ⟨gpos,⟨j,jne,js⟩,gl⟩:=nearestGap_positive_attained_minimum z inj i (fin_has_other_index hn i)
  obtain ⟨_,⟨k,hk,kne,ks⟩,rl⟩:=NLAIndividualReferenceSelectorGapMath.gapSq_attained n hn mem src i.val i.isLt
  have eq (l : Fin n) : distanceSq mem src i.val l.val=‖z i-z l‖^2:=by
    rw [NLAIndividualReferenceSelectorGapMath.distanceSq_eq_norm_sq,words i,words l]
  apply le_antisymm
  · rw [js]
    exact (rl j.val j.isLt (fun e=>jne (Fin.ext e))).trans_eq (eq j)
  · rw [ks,eq ⟨k,hk⟩]
    exact pow_le_pow_left₀ gpos.le (gl ⟨k,hk⟩ (fun e=>kne (congrArg Fin.val e))) 2

theorem selector_score_eq_square {n r s : ℕ} (D : SourceData n r s) (z : Fin n→ℂ) (pick : Selected D z)
    (a : MachineState) (dim : a.indices 0=n) (inj : Function.Injective z)
    (words : ∀ i : Fin n,NLAPolynomialDegree.readComplex a.memory (a.indices 114001) i.val=z i)
    (normR : ∀ i : Fin n,a.memory (a.indices 114002+2*i.val)=‖sourceRight D (z i) (pick.rc i)‖^2/
      ‖sourcePairing D (z i) (pick.rc i) (pick.lr i)‖^2)
    (normL : ∀ i : Fin n,a.memory (a.indices 114003+2*i.val)=‖sourceLeft D (z i) (pick.lr i)‖^2)
    (i : Fin n) : score a i.val=candidateRatio D z pick i^2 := by
  have gp:=(nearestGap_positive_attained_minimum z inj i (fin_has_other_index D.dimension i)).1
  have ge:=raw_gap_eq_square D.dimension a.memory (a.indices 114001) z words inj i
  simp only [score,dim,ge,if_neg (pow_ne_zero 2 gp.ne'),normR i,normL i,candidateRatio,div_pow,mul_pow]
  ring

theorem score_strict_iff {n r s : ℕ} (D : SourceData n r s) (z : Fin n→ℂ) (pick : Selected D z)
    (inj : Function.Injective z) (i : Fin n) (M : ℝ) (Mnonneg : 0≤M) (a : MachineState)
    (eq : score a i.val=candidateRatio D z pick i^2) (threshold : a.registers 114001=4*M) :
    (a.registers 114001^2<score a i.val) ↔ 4*M<candidateRatio D z pick i := by
  have gap := (nearestGap_positive_attained_minimum z inj i (fin_has_other_index D.dimension i)).1
  have nonneg : 0≤candidateRatio D z pick i:=by unfold candidateRatio;positivity
  rw [eq,threshold]
  constructor <;> intro h <;> nlinarith

end NLARootBatch
end
