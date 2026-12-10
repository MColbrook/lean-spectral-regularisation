module

public import SpectralRegularisation.Implementation.RootBatchQRSignPhysicalTermDirectionsWork
public import SpectralRegularisation.Implementation.RootBatchGeneralGainBankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace NLARootBatch.Packed
open Matrix WithLp DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootBatch.Proxy NLARootBatch.Log NLARootBatch.Gather

theorem sign_error_half (p : Parameters) : signEps p.n p.L≤1/2:=by
  have h : 1≤(p.n:ℝ):=by exact_mod_cast (show 1≤p.n by have:=p.order;omega)
  have l : 1≤1+(p.L:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) p.L]
  have n6:=one_le_pow₀ h (n:=6)
  have l2:=one_le_pow₀ l (n:=2)
  unfold signEps
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
  have product : (1:ℝ)≤(p.n:ℝ)^6*(1+(p.L:ℝ))^2:=one_le_mul_of_one_le_of_one_le n6 l2
  norm_num;nlinarith only [product]

theorem actual_gain_term_sizes {p : Parameters} {D E : CMatrix p.n} {m : ℕ} (s sig : MachineState) (raw nom : Bool→ℕ)
    (bank : GainBank p D E m sig raw nom)
    (nomU : ∀ j : Fin p.n,s.memory (s.indices 130805+j.val)=sig.memory (nom false+j.val))
    (nomV : ∀ j : Fin p.n,s.memory (s.indices 130806+j.val)=sig.memory (nom true+j.val))
    (X : CMatrix p.n) (error : ‖nominalLeft (inputTerm p.n s)-termLeft X (inputTerm p.n s)‖≤signEps p.n p.L):
    ‖termLeft X (inputTerm p.n s)‖≤1 ∧ ‖nominalRight (inputTerm p.n s)‖≤1/2:=by
  have sameU : nominalLeft (inputTerm p.n s)=storedOutputDirection p.n sig.memory (nom false):=by
    apply congrArg (WithLp.toLp 2);funext j;exact congrArg (fun x:ℝ=>(x:ℂ)) (nomU j)
  have sameV : nominalRight (inputTerm p.n s)=storedOutputDirection p.n sig.memory (nom true):=by
    apply congrArg (WithLp.toLp 2);funext j;exact congrArg (fun x:ℝ=>(x:ℂ)) (nomV j)
  let u:=termLeft X (inputTerm p.n s);let U:=nominalLeft (inputTerm p.n s)
  have hu : ‖U‖≤1/2:=by change ‖nominalLeft (inputTerm p.n s)‖≤1/2;rw [sameU];exact bank.left
  have diff : ‖u-U‖≤1/2:=(norm_sub_rev u U).le.trans (error.trans (sign_error_half p))
  have triangle : ‖u‖≤‖u-U‖+‖U‖:=by simpa using norm_add_le (u-U) U
  exact ⟨by change ‖u‖≤1;linarith,by rw [sameV];exact bank.right⟩
end NLARootBatch.Packed
end
