module

public import SpectralRegularisation.Implementation.RootGeneralCandidatePhysicalAuxiliaryWork

@[expose] public section

/-! Recover the inverse and the correction in the original basis. The right
factor of the correction is evaluable by thin products: the same G*Yinv
that generates the inverse also occurs in (G*Yinv-F*Sᴴ)*W₀. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralInverse
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors
  NLARootGeneralCandidate NLASourceDiagonalisationAccuracy

theorem recover_coordinates {n : ℕ} (L Y U K : CMatrix n) (unit : K*(L*Y*U)=1) :
    (U*K*L)*Y=1 ∧ Y*(U*K*L)=1 := by
  have cut : (K*(L*Y))*U=1 := by simpa only [Matrix.mul_assoc] using unit
  have rev:=mul_eq_one_comm.mp cut
  have inv : (U*K*L)*Y=1 := by simpa only [Matrix.mul_assoc] using rev
  exact ⟨inv,mul_eq_one_comm.mp inv⟩

theorem inverse_generators {n r : ℕ} (l z : Fin n → ℂ) (Q : Matrix (Fin n) (Fin r) ℂ)
    (G : Matrix (Fin r) (Fin n) ℂ) (Y V : CMatrix n) (hV : V*Y=1) (hY : Y*V=1)
    (displacement : diagonal l*Y-Y*diagonal z= -(Q*G)) :
    diagonal z*V-V*diagonal l=(V*Q)*(G*V) := by
  have h : V*(diagonal l*Y-Y*diagonal z)*V=V*diagonal l-diagonal z*V := by
    calc
      _ = (V*diagonal l)*(Y*V)-(V*Y)*(diagonal z*V) := by noncomm_ring
      _ = _ := by rw [hV,hY,Matrix.mul_one,Matrix.one_mul]
  rw [displacement,Matrix.mul_neg,Matrix.neg_mul] at h
  have hn:=congrArg Neg.neg h
  simpa only [neg_neg,neg_sub,Matrix.mul_assoc] using hn.symm

theorem original_inverse {n : ℕ} (X₀ W₀ Y V : CMatrix n) (old : W₀*X₀=1) (inv : V*Y=1) :
    (V*W₀)*(X₀*Y)=1 ∧ (X₀*Y)*(V*W₀)=1 := by
  have h : (V*W₀)*(X₀*Y)=1 := by
    calc
      _ = V*(W₀*X₀)*Y := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [old,Matrix.mul_one,inv]
  exact ⟨h,mul_eq_one_comm.mp h⟩

theorem correction_factors {n r s : ℕ} (D : SourceData n r s) (z : Fin n → ℂ)
    (Y V : CMatrix n) (G : Matrix (Fin r) (Fin n) ℂ)
    (inv : Y*V=1) (disp : diagonal D.eigenvals*Y-Y*diagonal z= -(D.Q*G)) :
    ((D.X₀*Y)*diagonal z-D.B*(D.X₀*Y))*(V*D.W₀)=
      (D.X₀*D.Q)*((G*V-D.F*D.Sᴴ)*D.W₀) := by
  have hYZ : Y*diagonal z-diagonal D.eigenvals*Y=D.Q*G := by
    simpa only [neg_sub,neg_neg] using congrArg Neg.neg disp
  have old : D.W₀*(D.X₀*Y)=Y := by rw [←Matrix.mul_assoc,D.inverse,Matrix.one_mul]
  have err : (D.X₀*Y)*diagonal z-D.B*(D.X₀*Y)=
      D.X₀*(D.Q*G-(D.Q*D.F*D.Sᴴ)*Y) := by
    rw [D.matrix,Matrix.mul_assoc _ D.W₀ _,old,←hYZ]
    simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_assoc]
    abel
  rw [err,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul]
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc Y V D.W₀,inv,Matrix.one_mul]
  simp only [Matrix.mul_sub]

end NLARootGeneralInverse
end
