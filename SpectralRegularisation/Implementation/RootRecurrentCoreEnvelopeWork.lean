module

public import SpectralRegularisation.Implementation.RootReferenceInverseDyadicWork
public import SpectralRegularisation.Implementation.RootReferenceDiscriminantBasisBoundWork
public import SpectralRegularisation.Implementation.RootRealDyadicCountMathWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLAMatrixVectorNormBridge
open scoped Matrix.Norms.L2Operator

theorem inverse_core_margin (p : Parameters) : 2+2*referenceInverseBits p≤(256*p.n*p.L)^8 := by
  let n:=p.n
  let L:=p.L
  have hn : 1≤n:=by have:=p.order;dsimp only [n];omega
  have hL : 1≤L:=p.level_positive
  have hn2 : 1≤n^2:=one_le_pow₀ hn
  have u : n*(n-1)≤n^2:=by rw [pow_two];apply Nat.mul_le_mul_left;omega
  have uL : L*(n*(n-1))≤n^2*L:=by simpa only [mul_comm] using Nat.mul_le_mul_left L u
  have nl : n^2≤n^2*L:=by simpa only [mul_one] using Nat.mul_le_mul_left (n^2) hL
  have g : referenceGapBits p≤7*(n^2*L):=by
    change L*(n*(n-1))+4+2*(n*(n-1))≤_;omega
  have big : referenceGapBits p*(2*n)≤7*(n^2*L)*(2*n):=Nat.mul_le_mul_right _ g
  have nsmall : n≤(n^2*L)*n:=by
    simpa only [one_mul] using Nat.mul_le_mul_right n (hn2.trans nl)
  have first : referenceInverseBits p≤16*(n^2*L*n):=by
    unfold referenceInverseBits
    change n+1+referenceGapBits p*(2*n)≤_
    rw [show 7*(n^2*L)*(2*n)=14*(n^2*L*n) by ring] at big
    omega
  have ll : L≤L^3:=by simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1≤3)
  have m1 : 1≤n^2*L*n:=(hn2.trans nl).trans (by simpa only [mul_one] using Nat.mul_le_mul_left (n^2*L) hn)
  have big2 : 2+2*referenceInverseBits p≤34*(n^2*L*n):=by omega
  have next : 34*(n^2*L*n)≤(256*n*L)^3:=by
    calc
      _ = 34*n^3*L := by ring
      _ ≤ 256^3*n^3*L^3 := by gcongr <;> norm_num
      _ = _ := by ring
  have pos : 1≤256*n*L:=by exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)))
  exact big2.trans (next.trans (pow_le_pow_right₀ pos (by decide : 3≤8)))

theorem corrected_reference_envelope (p : Parameters) (X W : CMatrix p.n) (w : ‖W‖≤(2:ℝ)^(referenceInverseBits p))
    (cols : ∀ i,‖columnMatrix X i‖≤1) :
    let M:=(2:ℝ)^(referenceInverseBits p)
    ‖X‖≤M ∧ ‖W‖≤M ∧ 4*M*M≤H p := by
  intro M
  have xs:=NLARootColumnScaleBounds.normalized_right_square X (fun i=>by simpa only [column_operator_norm_eq_euclidean,columnMatrix] using cols i)
  have hn : (1:ℝ)≤(p.n:ℝ):=by exact_mod_cast (show 1≤p.n by have:=p.order;omega)
  have ns : (p.n:ℝ)≤(p.n:ℝ)^2:=by nlinarith only [hn,mul_nonneg (sub_nonneg.mpr hn) (Nat.cast_nonneg p.n : (0:ℝ)≤p.n)]
  have xn : ‖X‖≤(p.n:ℝ):=(sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp (xs.trans ns)
  have en : p.n≤referenceInverseBits p:=by unfold referenceInverseBits;omega
  have xm:=xn.trans ((NLARootRealDyadicCount.nat_le_two_pow p.n).trans (pow_le_pow_right₀ (by norm_num) en))
  refine ⟨xm,w,?_⟩
  have eq : 4*M*M=(2:ℝ)^(2+2*referenceInverseBits p):=by
    rw [pow_add,pow_mul (2:ℝ) 2 (referenceInverseBits p)]
    dsimp only [M]
    rw [←pow_mul (2:ℝ) 2 (referenceInverseBits p),Nat.mul_comm 2 (referenceInverseBits p),pow_mul];ring
  rw [eq]
  exact pow_le_pow_right₀ (by norm_num) (inverse_core_margin p)
end NLARootTerminalContinuation
end
