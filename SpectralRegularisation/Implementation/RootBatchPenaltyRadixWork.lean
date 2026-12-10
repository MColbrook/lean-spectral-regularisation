module

public import SpectralRegularisation.Implementation.RootBatchPenaltyPaperPrecisionWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialProxyWork

@[expose] public section

/-! Integer height and packed field width for either real component
of the explicit proxy matrix. The Frobenius bound ensures every word
lies in the certified dyadic quantization interval. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

def penaltyHeight (p : Parameters) : ℕ := 2^(penaltyBits p.n p.L)
def fieldBits (p : Parameters) : ℕ := 2*penaltyBits p.n p.L+Nat.clog 2 (4*p.n)+1
def part (imag : Bool) (z : ℂ) : ℝ := if imag then z.im else z.re

theorem height_mesh (p : Parameters) : (penaltyHeight p:ℝ)*penaltyMesh p=p.delta := by
  simp only [penaltyHeight,penaltyMesh,Nat.cast_pow,Nat.cast_ofNat];field_simp

theorem field_width (p : Parameters) :
    1≤penaltyHeight p ∧ 2*penaltyHeight p<2^(fieldBits p) ∧
      (4*p.n:ℤ)*(penaltyHeight p:ℤ)^2<(2^(fieldBits p):ℕ) := by
  let h:=penaltyHeight p
  let d:=2^Nat.clog 2 (4*p.n)
  have cap : 4*p.n≤d:=Nat.le_pow_clog (by decide : 1<2) _
  have hn : 1≤p.n:=by have:=p.order;omega
  have hh : 1≤h:=by dsimp [h,penaltyHeight];exact Nat.one_le_pow _ _ (by decide)
  have de : 2^(fieldBits p)=h^2*d*2:=by
    simp only [fieldBits,h,d,penaltyHeight,pow_add,pow_one]
    rw [Nat.mul_comm 2 (penaltyBits p.n p.L),pow_mul]
  have dp : 0<d:=by omega
  have grow : h≤h^2:=by nlinarith only [Nat.mul_le_mul_right h hh]
  have positive : 0<h^2*d:=Nat.mul_pos (by positivity) dp
  have large : 2*h<h^2*d*2:=by
    have d2 : 2≤d:=by omega
    have x:=Nat.mul_le_mul_left (h^2) d2
    nlinarith only [x,grow,hh]
  refine ⟨hh,by rw [de];exact large,?_⟩
  have hNat : 4*p.n*h^2<h^2*d*2:=by
    have bc:=Nat.mul_le_mul_right (h^2) cap
    rw [Nat.mul_comm d] at bc
    omega
  rw [de]
  exact_mod_cast hNat

theorem proxy_word_range (p : Parameters) (E : CMatrix p.n) (cap : frob E≤p.delta) (imag : Bool) (i j : Fin p.n) :
    -(penaltyHeight p:ℝ)*penaltyMesh p≤part imag (E i j) ∧ part imag (E i j)≤(penaltyHeight p:ℝ)*penaltyMesh p := by
  have z:=((NLAResolventCofactorCaps.entry_le_operatorNorm E i j).trans (operator_le_frob E)).trans cap
  have a : |part imag (E i j)|≤p.delta:=by
    cases imag
    · exact (Complex.abs_re_le_norm _).trans z
    · exact (Complex.abs_im_le_norm _).trans z
  rw [neg_mul,height_mesh]
  exact abs_le.mp a

end NLARootBatch.Proxy
end
