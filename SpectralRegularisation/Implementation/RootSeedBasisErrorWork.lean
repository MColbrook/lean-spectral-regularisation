module

public import SpectralRegularisation.Implementation.RootSeedBasisMathWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedBasisMachine
open DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator

theorem conjugation_error_identity {n : ℕ} (L R H A : CMatrix n) (hRL : R*L=1) :
    R*H*L-A=R*(H-L*A*R)*L :=by
  have hx : R*(L*A*R)*L=A :=by
    calc
      _=(R*L)*A*(R*L) :=by noncomm_ring
      _=A :=by rw [hRL,one_mul,mul_one]
  calc
    R*H*L-A=R*H*L-R*(L*A*R)*L :=by rw [hx]
    _=R*(H-L*A*R)*L :=by noncomm_ring

theorem Output.basis_isUnit {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : Output q R s f pairs) :
    IsUnit (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 20) f.memory) :=
  ⟨⟨_,_,h.inverse_right,h.inverse_left⟩,rfl⟩

theorem Output.perturbation_error {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : Output q R s f pairs) (hDelta : 0 < s.registers 89) :
    ‖NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 23) f.memory-
      NLARootSeedInitializedMachine.inputMatrix s‖ < s.registers 89/4 :=by
  have hNormL:=h.left_norm
  have hNormR:=h.right_norm
  have hClip : ‖NLARootSeedInitializedMachine.reducedH s pairs-
      NLARootSeedHessenbergPair.traceLeft pairs*NLARootSeedInitializedMachine.inputMatrix s*
        NLARootSeedHessenbergPair.traceRight pairs‖ ≤ s.registers 89/64 :=by
    have hc:=NLARootSeedClipping.clippedH_correction_norm_le
      (NLARootSeedHessenbergPair.traceLeft pairs*NLARootSeedInitializedMachine.inputMatrix s*
        NLARootSeedHessenbergPair.traceRight pairs) (s.registers 89/128)
      (div_nonneg hDelta.le (by norm_num))
    simpa only [NLARootSeedInitializedMachine.reducedH,
      show 2*(s.registers 89/128)=s.registers 89/64 by ring] using hc
  rw [h.perturbation,conjugation_error_identity _ _ _ _ h.transform_right_inverse]
  calc
    _ ≤ (‖NLARootSeedHessenbergPair.traceRight pairs‖*
        ‖NLARootSeedInitializedMachine.reducedH s pairs-
          NLARootSeedHessenbergPair.traceLeft pairs*NLARootSeedInitializedMachine.inputMatrix s*
            NLARootSeedHessenbergPair.traceRight pairs‖)*
        ‖NLARootSeedHessenbergPair.traceLeft pairs‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ((100:ℝ)/99)*(s.registers 89/64)*1 :=by gcongr
    _ < s.registers 89/4 :=by nlinarith

theorem Output.reduced_norm_lt_two {q R : ℕ} {s f : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (h : Output q R s f pairs) (hA : ‖NLARootSeedInitializedMachine.inputMatrix s‖ ≤ 1)
    (hDelta : 0 < s.registers 89) (hSmall : s.registers 89 < 1/2) :
    ‖NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) f.memory‖ < 2 :=by
  have hNormL:=h.left_norm
  have hNormR:=h.right_norm
  have hNorm : ‖NLARootSeedHessenbergPair.traceLeft pairs*
      NLARootSeedInitializedMachine.inputMatrix s*NLARootSeedHessenbergPair.traceRight pairs‖ ≤ (100:ℝ)/99 :=by
    calc
      _ ≤ (‖NLARootSeedHessenbergPair.traceLeft pairs‖*‖NLARootSeedInitializedMachine.inputMatrix s‖)*
          ‖NLARootSeedHessenbergPair.traceRight pairs‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (1:ℝ)*1*(100/99) :=by gcongr
      _=(100:ℝ)/99 :=by ring
  rw [h.hmatrix]
  exact NLARootSeedClipping.clippedH_norm_lt_two _ _
    (le_of_lt (div_pos hDelta (by norm_num))) (by linarith) hNorm

end NLARootSeedBasisMachine
end
