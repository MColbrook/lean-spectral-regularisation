module

public import SpectralRegularisation.Implementation.RootSeedBasisErrorWork
public import SpectralRegularisation.Implementation.RootSeedKrylovBoundsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedBasisMachine
open DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator

theorem inverse_factor {n : ℕ} (L R K C : CMatrix n)
    (hRL : R*L=1) (hLeft : C*(R*K)=1) : C=K⁻¹*L :=by
  have hK : (C*R)*K=1 :=by simpa only [Matrix.mul_assoc] using hLeft
  have hInv : K⁻¹=C*R:=Matrix.inv_eq_left_inv hK
  calc
    C=C*(R*L) :=by rw [hRL,Matrix.mul_one]
    _=(C*R)*L :=by rw [Matrix.mul_assoc]
    _=K⁻¹*L :=by rw [hInv]

theorem inverse_factor_norm {n : ℕ} (L R K C : CMatrix n)
    (hRL : R*L=1) (hLeft : C*(R*K)=1) (hL : ‖L‖ ≤ 1) :
    ‖C‖ ≤ ‖K⁻¹‖ :=by
  rw [inverse_factor L R K C hRL hLeft]
  calc
    ‖K⁻¹*L‖ ≤ ‖K⁻¹‖*‖L‖:=norm_mul_le _ _
    _ ≤ ‖K⁻¹‖*1:=mul_le_mul_of_nonneg_left hL (norm_nonneg _)
    _=‖K⁻¹‖:=mul_one _

theorem Output.before_clipping_hessenberg {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : Output q R s f pairs) :
    NLARootSeedKrylov.upperHessenberg
      (NLARootSeedHessenbergPair.traceLeft pairs*
        NLARootSeedInitializedMachine.inputMatrix s*
        NLARootSeedHessenbergPair.traceRight pairs) :=by
  intro row col hBelow
  have hZero:=h.hessenberg row col hBelow
  rw [h.hmatrix] at hZero
  have hNe : row.val ≠ col.val+1:=by omega
  simpa only [NLARootSeedInitializedMachine.reducedH,
    NLARootSeedClipping.clippedH_outside _ _ row col hNe] using hZero

theorem Output.before_clipping_norm {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : Output q R s f pairs)
    (hA : ‖NLARootSeedInitializedMachine.inputMatrix s‖ ≤ 1) :
    ‖NLARootSeedHessenbergPair.traceLeft pairs*
      NLARootSeedInitializedMachine.inputMatrix s*
      NLARootSeedHessenbergPair.traceRight pairs‖ ≤ (100:ℝ)/99 :=by
  calc
    _ ≤ (‖NLARootSeedHessenbergPair.traceLeft pairs‖*
        ‖NLARootSeedInitializedMachine.inputMatrix s‖)*
        ‖NLARootSeedHessenbergPair.traceRight pairs‖ :=
      le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right
        (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1*1)*((100:ℝ)/99) :=by
      gcongr
      · exact h.left_norm
      · exact h.right_norm
    _=(100:ℝ)/99 :=by norm_num

theorem Output.basis_norm_le {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : Output q R s f pairs)
    (hA : ‖NLARootSeedInitializedMachine.inputMatrix s‖ ≤ 1)
    (hDelta : 0 < s.registers 89) (hSmall : s.registers 89 < 1/2) :
    ‖NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 20) f.memory‖ ≤
      ((100:ℝ)/99)*((s.indices 0:ℝ)*2^(s.indices 0)) :=by
  have hReduced : ‖NLARootSeedInitializedMachine.reducedH s pairs‖ ≤ 2 :=by
    rw [←h.hmatrix]
    exact le_of_lt (h.reduced_norm_lt_two hA hDelta hSmall)
  rw [h.basis]
  calc
    _ ≤ ‖NLARootSeedHessenbergPair.traceRight pairs‖*
      ‖NLARootSeedKrylov.krylovMatrix (NLARootSeedInitializedMachine.reducedH s pairs)‖ :=
        norm_mul_le _ _
    _ ≤ ((100:ℝ)/99)*((s.indices 0:ℝ)*2^(s.indices 0)) :=by
      gcongr
      · exact h.right_norm
      · exact NLARootSeedKrylovBounds.krylovMatrix_norm_le _ hReduced

theorem Output.inverse_norm_le {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : Output q R s f pairs)
    (hA : ‖NLARootSeedInitializedMachine.inputMatrix s‖ ≤ 1)
    (hDelta : 0 < s.registers 89) (hSmall : s.registers 89 < 1/2)
    (scale : ℝ) (hScale : 1 ≤ scale) (hnScale : (s.indices 0:ℝ) ≤ scale)
    (hCap : (s.indices 0:ℝ)*2^(s.indices 0) ≤ scale^3) :
    ‖NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 24) f.memory‖ ≤
      scale^(4*s.indices 0)/(s.registers 89/128)^(s.indices 0*(s.indices 0-1)/2) :=by
  have hLeft : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 24) f.memory*
      (NLARootSeedHessenbergPair.traceRight pairs*
        NLARootSeedKrylov.krylovMatrix (NLARootSeedInitializedMachine.reducedH s pairs))=1 :=by
    simpa only [h.basis] using h.inverse_left
  have hC:=inverse_factor_norm (NLARootSeedHessenbergPair.traceLeft pairs)
    (NLARootSeedHessenbergPair.traceRight pairs)
    (NLARootSeedKrylov.krylovMatrix (NLARootSeedInitializedMachine.reducedH s pairs))
    (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 24) f.memory)
    h.transform_right_inverse hLeft h.left_norm
  refine le_trans hC ?_
  exact NLARootSeedKrylovBounds.clipped_krylov_inverse_norm_le _
    h.before_clipping_hessenberg (h.before_clipping_norm hA) (s.registers 89/128) scale
    (by positivity) (by linarith) hScale hnScale hCap

end NLARootSeedBasisMachine
end
