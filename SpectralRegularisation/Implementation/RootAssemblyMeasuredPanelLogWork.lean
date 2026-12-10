module

public import SpectralRegularisation.Implementation.RootBatchRankPreparedSceneExactHeapWork
public import SpectralRegularisation.Implementation.RootIndividualPhaseLevelClockWork

@[expose] public section
noncomputable section
namespace NLARootBatch.Gather
open NLARootLocalStagePotential NLARootIndividualReference
theorem measured_panel_top_digits (p:Parameters)(B m r l c:ℕ)(hm:m≤p.n)(hr:r≤p.n)(hl:l≤p.n)
    (base:Nat.clog 2 (B+1)≤c*(p.L+1)):
    Nat.clog 2 (measuredPanelTop B p.n m r l+1)≤(c+16)*(p.L+1):=by
  let n:=p.n
  have nm:n*m≤n*n:=Nat.mul_le_mul_left n hm
  have mr:m*r≤n*n:=Nat.mul_le_mul hm hr
  have ml:m*l≤n*n:=Nat.mul_le_mul hm hl
  have area:(n+1)*(m+1)≤(n+1)^2:=by simpa only [pow_two] using Nat.mul_le_mul_left (n+1) (Nat.add_le_add_right hm 1)
  have f:measuredPanelTop B n m r l+1≤B+1+11000*(n+1)^2:=by
    dsimp only [measuredPanelTop,rightBase,leftBase]
    ring_nf at nm mr ml area ⊢
    omega
  have z:B+1+11000*(n+1)^2≤(B+1)*((2^14)*(n+1)^2):=by
    have big:1≤(n+1)^2:=one_le_pow₀ (by omega)
    have extra:B≤B*((n+1)^2):=Nat.le_mul_of_pos_right _ big
    nlinarith only [big,extra,Nat.zero_le (B*(n+1)^2)]
  have b2:B+1≤2^(c*(p.L+1)):=(Nat.le_pow_clog (by decide : 1<2) _).trans (Nat.pow_le_pow_right (by decide) base)
  have n2:n+1≤2^p.L:=(Nat.le_pow_clog (by decide : 1<2) _).trans (Nat.pow_le_pow_right (by decide) (dimension_log_within_level p))
  apply Nat.clog_le_of_le_pow
  calc _ ≤ (B+1)*((2^14)*(n+1)^2):=f.trans z
       _ ≤ 2^(c*(p.L+1))*(2^14*(2^p.L)^2):=by gcongr
       _ = 2^(c*(p.L+1)+(14+p.L*2)):=by simp only [pow_add,pow_mul]
       _ ≤ _:=Nat.pow_le_pow_right (by decide) (by nlinarith)
end NLARootBatch.Gather
end
