module

public import SpectralRegularisation.Implementation.RootFirstIndividualSourceGainWork
public import SpectralRegularisation.Implementation.RootOldPoleReferenceDistanceWork

@[expose] public section

/-! The actual seed supplies a much smaller dyadic norm bound than the
final envelope H. This leaves room for the squared coordinate threshold
and the product of old gaps at the first reference change. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualUpdate
open Matrix DeterministicSpectralRegularisation NLARootLiteralFirstSelection NLARootLocalStagePotential
  NLARootOldPoleBasisDyadic NLARootOldPoleScaleLower NLAMatrixMemoryRefinement NLAIndividualCoordinateAdjustment
open scoped Matrix.Norms.L2Operator BigOperators

def basisExponent (n L : ℕ) := 64*n*n*L+L+1
def floorExponent (n L : ℕ) := 5*L+2*basisExponent n L+9

theorem selector_basis_size {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program} {p : Parameters} {s : MachineState}
    (h : Result n A δ seed p s) :
    ‖matrix n s 120002‖≤(2:ℝ)^(basisExponent n p.L) ∧ ‖matrix n s 120003‖≤(2:ℝ)^(basisExponent n p.L) := by
  obtain ⟨tn,total,hh⟩:=h.history
  obtain ⟨seedState,normed,phase,rad,thr,stats,sel0,sel,a,tp,tr,ts,tq,td,
    _,_,_,c,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,mem,_,_,xp,wp,_⟩:=hh
  let raw:=NLARootSeedLiteralPrefix.literalInput n A δ
  have hf:=NLARootSeedLiteralPrefix.literal_input_fields n A δ
  have nr : raw.indices 0=n:=hf.2.1
  have dr : raw.registers 89=δ:=hf.2.2.2.1
  have nn : normed.indices 0=n:=c.normalized.original.dimension.trans nr
  have xspan:=c.normalized.normalized_spans 91088 (Or.inl rfl)
  have wspan:=c.normalized.normalized_spans 91089 (Or.inr rfl)
  rw [nn] at xspan wspan
  have xlim:=c.right_bound
  have wlim:=c.dual_bound
  unfold NLARootSeedNormalizedCertificate.matrix at xlim wlim
  rw [nn,nr] at xlim wlim
  have rawlim:=c.raw_condition
  unfold NLARootSeedNormalizedStrong.rawCap at rawlim
  rw [nr,dr] at rawlim
  have hd : 0<δ:=h.parameter_delta ▸ p.delta_positive
  have hu : δ≤1:=by rw [←h.parameter_delta];linarith only [p.delta_half]
  have hn : 2≤n:=h.parameter_n ▸ p.order
  have cover:=p.level_cover
  rw [h.parameter_n,h.parameter_delta] at cover
  have rawSize:=rawlim.trans (raw_condition_dyadic n p.L δ hn hd hu cover)
  have order:=NLARootSeedTriangularSubstitutionDyadic.cover_dimension n p.L δ hd hu cover
  have x:=NLASeedEigenvectorDirectMeaning.matrix_prefix n _ _ _ _ xspan mem
  have w:=NLASeedEigenvectorDirectMeaning.matrix_prefix n _ _ _ _ wspan mem
  unfold matrix
  rw [xp,wp,x,w]
  refine ⟨xlim.trans (order.trans (pow_le_pow_right₀ (by norm_num) (by unfold basisExponent;omega))),?_⟩
  calc
    _ ≤ 2*(n:ℝ)*NLARootSeedNormalizedStrong.rawProduct seedState := wlim
    _ ≤ 2*(2:ℝ)^p.L*(2:ℝ)^(64*n*n*p.L) :=
      mul_le_mul (mul_le_mul_of_nonneg_left order (by norm_num)) rawSize
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    _ = _ := by unfold basisExponent;rw [pow_add,pow_add];ring

theorem floor_lower {n L : ℕ} (X W : CMatrix n) (hn : 1≤n) (hN : (n:ℝ)≤(2:ℝ)^L)
    (hx : ‖X‖≤(2:ℝ)^(basisExponent n L)) (hw : ‖W‖≤(2:ℝ)^(basisExponent n L)) :
    ((2:ℝ)^(floorExponent n L))⁻¹ ≤ threshold X W := by
  let P:ℝ:=(2:ℝ)^(3*L+2*basisExponent n L+1)
  have x : (n:ℝ)*(1+frobeniusSquared X)≤P:=field_denominator_dyadic hn hN X hx
  have w : (n:ℝ)*(1+frobeniusSquared W)≤P:=field_denominator_dyadic hn hN W hw
  have n0:=Nat.cast_nonneg n (α:=ℝ)
  have npos : (0:ℝ)<n:=by exact_mod_cast (by omega : 0<n)
  have pos : 0<100*(n:ℝ)^3*(1+frobeniusSquared X+frobeniusSquared W):=by
    have:=frobeniusSquared_nonneg X;have:=frobeniusSquared_nonneg W;positivity
  unfold threshold
  rw [one_div]
  apply inv_anti₀ pos
  have tw : (n:ℝ)*(1+frobeniusSquared X+frobeniusSquared W)≤2*P:=by linarith only [x,w,n0]
  calc
    _ = (100*(n:ℝ)^2)*((n:ℝ)*(1+frobeniusSquared X+frobeniusSquared W)) := by ring
    _ ≤ (100*((2:ℝ)^L)^2)*(2*P) := mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ n0 hN 2) (by norm_num)) tw (by have:=frobeniusSquared_nonneg X;have:=frobeniusSquared_nonneg W;positivity) (by positivity)
    _ ≤ 256*((2:ℝ)^L)^2*P := by dsimp only [P];nlinarith only [mul_nonneg (sq_nonneg ((2:ℝ)^L)) (show 0≤(2:ℝ)^(3*L+2*basisExponent n L+1) by positivity)]
    _ = _ := by
      dsimp only [P,floorExponent]
      rw [show (256:ℝ)=(2:ℝ)^8 by norm_num,←pow_mul,←pow_add,←pow_add]
      congr 1 <;> omega

end NLARootFirstIndividualUpdate
end
