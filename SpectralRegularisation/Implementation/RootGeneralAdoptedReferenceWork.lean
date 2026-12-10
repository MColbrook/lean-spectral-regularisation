module

public import SpectralRegularisation.Implementation.RootGeneralRetainedAdoptionWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialAlgebraWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialLogNumericsWork

@[expose] public section

/-! The same halted correction is usable as a simple-spectrum reference for
the following local iteration. Its penalty matrix is unchanged, so the stored
correction incurs at most the discriminant loss in the paper's potential. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLARootGeneralAuxiliaryLayout NLARootGeneralAuxiliaryProduct
  NLARootGeneralInverse NLARootGeneralCandidate NLAFFTClientCauchyDenseCanonicalData
  NLAFFTClientStoredCandidatePrefix NLAResolventTrueVectors NLAFFTClientResolventStoredSourceData
  NLARootLocalStagePotential NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator

theorem matched_next_reference {n r s : ℕ} (D : SourceData n r s) (z : Fin n → ℂ)
    (η : ℝ) (hη : η≤1) (fine : ∀ j,‖z j-D.μ j‖ ≤ η*D.H⁻¹^(100*n)) :
    Function.Injective z ∧ ∀ i j, i≠j → ‖z i-z j‖⁻¹≤2*D.H := by
  have hH : 0<D.H:=by linarith [D.H_large]
  have ht : D.H⁻¹≤1 := inv_le_one_of_one_le₀ (by linarith [D.H_large])
  have half : (1/2:ℝ)≤1-(1/10:ℝ)*D.H⁻¹ := by linarith
  have cap (i j : Fin n) (ij : i≠j) : (2*D.H)⁻¹ ≤ ‖z i-z j‖ := by
    have oldpos := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h=>ij (current_roots_injective D h)))
    have old := (inv_le_comm₀ oldpos hH).mp (D.gaps i j ij)
    have halfGap:=mul_le_mul_of_nonneg_right half (norm_nonneg (D.μ i-D.μ j))
    have oldHalf:=mul_le_mul_of_nonneg_left old (by norm_num : (0:ℝ)≤1/2)
    calc
      _ = (1/2:ℝ)*D.H⁻¹ := by rw [_root_.mul_inv_rev];ring
      _ ≤ _ := oldHalf.trans (halfGap.trans (matched_relative_gap D z η hη fine ij))
  have positive (i j : Fin n) (ij : i≠j) : 0<‖z i-z j‖ :=
    (inv_pos.mpr (mul_pos (by norm_num : (0:ℝ)<2) hH)).trans_le (cap i j ij)
  constructor
  · intro i j h
    by_contra ij
    exact (sub_ne_zero.mp (norm_pos_iff.mp (positive i j ij))) h
  · intro i j ij
    exact (inv_le_comm₀ (positive i j ij) (mul_pos (by norm_num : (0:ℝ)<2) hH)).mpr (cap i j ij)

theorem halted_adoption_reference {q R r s lambda Q F S query X W B : ℕ}
    (p : Parameters) (sch : NLAFixedRankMatrix.Scheme q R) {C : ℝ} (ready : FastRetainedAdoption sch C)
    (D : SourceData p.n r s) (E : CMatrix p.n) (a : MachineState) (pc : a.pc=0)
    (inputs : NLALocalIterationCandidateData.Inputs p.n r s lambda Q F S query X W B a)
    (stored : Stored D lambda Q F S X W a) (live : NLARootGeneralCandidate.Live p.n r s lambda Q F S query X W B)
    (old : Function.Injective D.eigenvals) (η : ℝ) (hη : 0≤η) (hη1 : η≤1)
    (fine : ∀ j,‖vectorWords p.n a.memory query j-D.μ j‖ ≤ η*D.H⁻¹^(100*p.n))
    {ticks : ℕ} {f : MachineState} (ex : execute (sourceCorrectionProgram sch) ticks a=some f)
    (hh : Halted (sourceCorrectionProgram sch) f) :
    let z:=vectorWords p.n a.memory query
    let Δ:=rawMatrix f.memory (bank f 53) p.n p.n
    Function.Injective z ∧ (∀ i j,i≠j → ‖z i-z j‖⁻¹≤2*D.H) ∧
    (D.B+Δ).charpoly=(∏ i, (Polynomial.X-Polynomial.C (z i))) ∧ (D.B+Δ).charpoly.Separable ∧
    potential p (corrected ⟨D.B,E⟩ Δ) ≥ potential p ⟨D.B,E⟩+Real.log (9/10:ℝ) ∧
    potential p (corrected ⟨D.B,E⟩ Δ) ≥ potential p ⟨D.B,E⟩-1/4 := by
  obtain ⟨ticks',f',ex',hh',_,_,_,_,_,_,_,_,_,_,_,wx,_,_,_,_,diag,_,retained,_⟩:=
    ready D a pc inputs stored live old η hη hη1 fine
  have same:=(execute_halted_trace_unique (sourceCorrectionProgram sch) a f f' ticks ticks' ex ex' hh hh').2
  subst f'
  let z:=vectorWords p.n a.memory query
  let Δ:=rawMatrix f.memory (bank f 53) p.n p.n
  have nz : D.B.charpoly.discr≠0:=by
    intro eq
    exact (monic_discriminant_zero_iff_not_separable _ D.B.charpoly_monic
      (by simpa using (show 0<p.n by have:=D.dimension;omega))).mp eq D.simple
  obtain ⟨inj,gap⟩:=matched_next_reference D z η hη1 fine
  have loss:=correction_loss p ⟨D.B,E⟩ Δ nz retained
  exact ⟨inj,gap,charpoly_of_diagonalization _ _ _ _ wx diag,
    (charpoly_separable_iff_injective _ _ _ _ wx diag).mpr inj,loss,by linarith [log_retention_lower]⟩

end NLARootGeneralGenerator
end
