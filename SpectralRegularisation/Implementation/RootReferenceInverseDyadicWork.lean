module

public import SpectralRegularisation.Implementation.RootReferenceDiscriminantBasisBoundWork
public import SpectralRegularisation.Implementation.RootRealDyadicCountMathWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLAMatrixVectorNormBridge
open scoped Matrix.Norms.L2Operator

def referenceInverseBits (p : Parameters) := p.n+1+referenceGapBits p*(2*p.n)

theorem inverse_bits_below_source (p : Parameters) : referenceInverseBits p≤(256*p.n*p.L)^8 := by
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
  have next : 16*(n^2*L*n)≤(256*n*L)^3:=by
    calc
      _ = 16*n^3*L := by ring
      _ ≤ 256^3*n^3*L^3 := by gcongr <;> norm_num
      _ = _ := by ring
  have pos : 1≤256*n*L:=by exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)))
  exact first.trans (next.trans (pow_le_pow_right₀ pos (by decide : 3≤8)))

theorem inverse_dyadic (p : Parameters) (B X W : CMatrix p.n) (v : Fin p.n→ℂ)
    (inv : W*X=1) (diag : B=X*diagonal v*W) (inj : Function.Injective v)
    (normB : ‖B‖≤2) (floor : G0 p≤‖B.charpoly.discr‖)
    (cols : ∀ i,(8/9:ℝ)≤‖columnMatrix X i‖) :
    ‖W‖≤(2:ℝ)^(referenceInverseBits p) ∧ (2:ℝ)^(referenceInverseBits p)≤H p := by
  have w:=normalized_inverse_norm p B X W v inv diag inj normB floor cols
  have nle:=NLARootRealDyadicCount.nat_le_two_pow p.n
  have dy : (p.n:ℝ)*(2*((2:ℝ)^(referenceGapBits p))^(2*p.n))≤(2:ℝ)^(referenceInverseBits p) := by
    calc
      _ ≤ (2:ℝ)^p.n*(2*((2:ℝ)^(referenceGapBits p))^(2*p.n)) :=
        mul_le_mul_of_nonneg_right nle (by positivity)
      _ = 2^(referenceInverseBits p) := by
        unfold referenceInverseBits
        rw [pow_add (2:ℝ) (p.n+1),pow_succ (2:ℝ) p.n,pow_mul (2:ℝ) (referenceGapBits p)]
        ring
  exact ⟨w.trans dy,pow_le_pow_right₀ (by norm_num) (inverse_bits_below_source p)⟩
end NLARootTerminalContinuation
end
