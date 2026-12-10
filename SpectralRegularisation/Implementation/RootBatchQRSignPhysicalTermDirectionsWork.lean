module

public import SpectralRegularisation.Implementation.RootBatchQRReferenceSignErrorWork
public import SpectralRegularisation.Implementation.RootBatchAcceptedRecordErrorWork
public import SpectralRegularisation.Implementation.RootBatchMatrixPlaneSetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace NLARootBatch.Packed
open Matrix WithLp DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootBatch.Proxy NLARootBatch.Log NLARootBatch.Gather
open scoped Matrix.Norms.L2Operator

theorem complex_of_real_sign_dot {n : ℕ} (a : Fin n→ℂ) (u : Fin n→ℝ) :
    (⟨∑ j,(a j).re*u j,∑ j,(a j).im*u j⟩:ℂ)=∑ j,a j*(u j:ℂ):=by
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

theorem actual_signed_term_directions {n L : ℕ} (s sig : MachineState) (raw nom : Bool→ℕ) (sg : SignBank n sig raw nom)
    (bits : Fin n→ℕ) (floor : ∀ i,42+10*L≤7*bits i) (dim : n≤2^L) (X W : CMatrix n)
    (inverse : X*W=1) (cols : ∀ i,‖basisColumn X i‖≤2) (rows : ∀ i,‖basisDualRow W i‖≤(2:ℝ)^(bits i))
    (nomU : ∀ j : Fin n,s.memory (s.indices 130805+j.val)=sig.memory (nom false+j.val))
    (nomV : ∀ j : Fin n,s.memory (s.indices 130806+j.val)=sig.memory (nom true+j.val))
    (wa : ∀ i : Fin n,∀ p : Bool,s.memory (s.indices 130803+2*i.val+(if p then 1 else 0))=
      ∑ j : Fin n,complexPlane p (roundedReferenceW bits W i j)*sig.memory (nom false+j.val))
    (xb : ∀ i : Fin n,∀ p : Bool,s.memory (s.indices 130804+2*i.val+(if p then 1 else 0))=
      ∑ j : Fin n,complexPlane p (roundedReferenceX bits X j i)*sig.memory (nom true+j.val)) :
    ‖nominalLeft (inputTerm n s)-termLeft X (inputTerm n s)‖≤signEps n L ∧
    ‖nominalRight (inputTerm n s)-termRight W (inputTerm n s)‖≤signEps n L:=by
  let u:=nominalLeft (inputTerm n s);let v:=nominalRight (inputTerm n s)
  have us (j : Fin n) : u j=(sig.memory (nom false+j.val):ℂ):=by
    change (s.memory (s.indices 130805+j.val):ℂ)=_;rw [nomU]
  have vs (j : Fin n) : v j=(sig.memory (nom true+j.val):ℂ):=by
    change (s.memory (s.indices 130806+j.val):ℂ)=_;rw [nomV]
  have capu (j : Fin n) : ‖u j‖≤1:=by rw [us,Complex.norm_real,Real.norm_eq_abs];exact bank_nominal_small sig raw nom sg false j
  have capv (j : Fin n) : ‖v j‖≤1:=by rw [vs,Complex.norm_real,Real.norm_eq_abs];exact bank_nominal_small sig raw nom sg true j
  have lr := rounded_reference_sign_directions bits floor dim X W inverse u v capu capv cols rows
  have avec : (inputTerm n s).a=roundedReferenceW bits W *ᵥ (fun j=>u j):=by
    funext i
    change (⟨s.memory (s.indices 130803+2*i.val),s.memory (s.indices 130803+2*i.val+1)⟩:ℂ)=_
    have r:=wa i false;have im:=wa i true;simp [complexPlane] at r im
    rw [r,im,complex_of_real_sign_dot];simp only [Matrix.mulVec,dotProduct,us]
  have bvec : (inputTerm n s).b=(fun j=>star (v j)) ᵥ* roundedReferenceX bits X:=by
    funext i
    change (⟨s.memory (s.indices 130804+2*i.val),s.memory (s.indices 130804+2*i.val+1)⟩:ℂ)=_
    have r:=xb i false;have im:=xb i true;simp [complexPlane] at r im
    rw [r,im,complex_of_real_sign_dot];simp only [Matrix.vecMul,dotProduct,vs,Complex.star_def,Complex.conj_ofReal,mul_comm]
  simpa only [termLeft,termRight,avec,bvec] using lr
end NLARootBatch.Packed
end
