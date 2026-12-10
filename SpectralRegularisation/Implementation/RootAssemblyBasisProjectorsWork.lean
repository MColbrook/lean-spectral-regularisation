module


public import SpectralRegularisation
public import SpectralRegularisation.Implementation.RootAssemblyProjectorCorrectionWork

@[expose] public section


noncomputable section
namespace NLARootAssemblyBasisProjectors

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- A column times its dual row, allowing the block-sum index type used
during assembly. On the natural Fin indexing this is the frozen basisProjector. -/
def P {m : Type} (X W : Matrix m m ℂ) (i : m) : Matrix m m ℂ :=
  fun r c => X r i * W i c

theorem P_fin {n : ℕ} (X W : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    P X W i = DeterministicSpectralRegularisation.basisProjector X W i := by
  ext r c
  simp [P]

theorem sum_P {m : Type} [Fintype m] (X W : Matrix m m ℂ) : ∑ i, P X W i = X * W := by
  ext r c
  simp [P,Matrix.sum_apply,Matrix.mul_apply]

theorem P_conjugate {m : Type} [Fintype m] (S X W J : Matrix m m ℂ) (i : m) :
    P (S * X) (W * J) i = S * P X W i * J := by
  ext r c
  simp only [P,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem child_projectors {m : Type} [Fintype m] [DecidableEq m] (U V : Matrix m m ℂ)
    (w : m → ℂ) (hVU : V * U = 1) (j : m) :
    (U * diagonal w * V) * P U V j = w j • P U V j := by
  have step : V * P U V j = P (V * U) V j := by
    ext r c
    simp only [P,Matrix.mul_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _; ring
  rw [Matrix.mul_assoc, Matrix.mul_assoc, step, hVU]
  ext r c
  simp [P,Matrix.diagonal_apply,Matrix.mul_apply,Matrix.one_apply,mul_ite,mul_comm,mul_left_comm]

theorem divided_entry {p ell : ℕ} (X W : Matrix (Fin p) (Fin p) ℂ)
    (U V : Matrix (Fin ell) (Fin ell) ℂ) (C : Matrix (Fin p) (Fin ell) ℂ)
    (i : Fin p) (j : Fin ell) (r : Fin p) (s : Fin ell) :
    (P X W i * C * P U V j) r s = X r i * (W * C * U) i j * V j s := by
  simp only [P,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring

/-- The two computed full basis/inverse blocks produce exactly the divided
projector entries used on the left of the projector-sum recurrence. -/
theorem actual_block_projectors {p ell : ℕ} (v : Fin p → ℂ) (w : Fin ell → ℂ)
    (X W : Matrix (Fin p) (Fin p) ℂ) (U V : Matrix (Fin ell) (Fin ell) ℂ)
    (C : Matrix (Fin p) (Fin ell) ℂ) :
    let K := W * C * U
    let D : Matrix (Fin p) (Fin ell) ℂ := fun i j => K i j / (w j - v i)
    let Y := fromBlocks X (X * D) 0 U
    let Z := fromBlocks W (-(D * V)) 0 V
    let E := fun i j => (v i - w j)⁻¹ • (P X W i * C * P U V j)
    (∀ i, P Y Z (Sum.inl i) = fromBlocks (P X W i) (∑ j, E i j) 0 0) ∧
    (∀ j, P Y Z (Sum.inr j) = fromBlocks 0 (-(∑ i, E i j)) 0 (P U V j)) := by
  intro K D Y Z E
  have hE (i j r s) : E i j r s = - (X r i * D i j * V j s) := by
    change (v i - w j)⁻¹ * (P X W i * C * P U V j) r s = _
    rw [divided_entry]
    change _ = -(X r i * ((W * C * U) i j / (w j - v i)) * V j s)
    rw [show w j - v i = -(v i - w j) by ring,div_eq_mul_inv,inv_neg]
    ring
  constructor
  · intro i
    ext r s
    cases r with
    | inl r =>
      cases s with
      | inl s => rfl
      | inr s =>
        change X r i * (-(D * V) i s) = (∑ j, E i j) r s
        rw [Matrix.sum_apply]
        simp only [hE,Matrix.mul_apply,Finset.sum_neg_distrib,mul_neg,Finset.mul_sum,mul_assoc]
    | inr r =>
      cases s <;> simp [P,Y,Z,fromBlocks]
  · intro j
    ext r s
    cases r with
    | inl r =>
      cases s with
      | inl s => simp [P,Y,Z,fromBlocks]
      | inr s =>
        change (X * D) r j * V j s = -((∑ i, E i j) r s)
        rw [Matrix.sum_apply]
        simp only [hE,Matrix.mul_apply,Finset.sum_neg_distrib,neg_neg,Finset.sum_mul]
    | inr r =>
      cases s with
      | inl s => simp [P,Y,Z,fromBlocks]
      | inr s => rfl


/-- The pre-numerical projector recurrence for the actual assembled
column-times-dual-row basis projectors, after conjugating back. The old
projector equation is stated for the original triangular action. The
trailing resolution of identity is derived from the child inverse. -/
theorem actual_projector_recurrence {p ell : ℕ} (v : Fin p → ℂ) (w : Fin ell → ℂ)
    (G X W : Matrix (Fin p) (Fin p) ℂ) (H Δ U V : Matrix (Fin ell) (Fin ell) ℂ)
    (C : Matrix (Fin p) (Fin ell) ℂ) (R : Fin p → Matrix (Fin p) (Fin ell) ℂ)
    (S J : Matrix (Fin p ⊕ Fin ell) (Fin p ⊕ Fin ell) ℂ)
    (σ : Fin p → ℝ) (A F : ℝ) (hA : 0 ≤ A) (hsep : ∀ i j, v i ≠ w j)
    (hUV : U * V = 1) (hVU : V * U = 1) (hH : H + Δ = U * diagonal w * V)
    (hOld : ∀ i,
      let O := fromBlocks (P X W i) (R i) 0 (0 : Matrix (Fin ell) (Fin ell) ℂ)
      O * fromBlocks G C 0 H = v i • O)
    (hR : ∀ i, ‖fromBlocks (P X W i) (R i) 0 (0 : Matrix (Fin ell) (Fin ell) ℂ)‖ ≤ A * σ i)
    (hF : ∀ j, (∑ i, σ i / ‖v i - w j‖) ≤ F) :
    let K := W * C * U
    let D : Matrix (Fin p) (Fin ell) ℂ := fun i j => K i j / (w j - v i)
    let Y := fromBlocks X (X * D) 0 U
    let Z := fromBlocks W (-(D * V)) 0 V
    let old := ∑ i, ‖fromBlocks (P X W i) (R i) 0 (0 : Matrix (Fin ell) (Fin ell) ℂ)‖
    (∑ a, ‖P (S * Y) (Z * J) a‖) ≤ (‖S‖ * ‖J‖) *
      (old + (1 + old + 2 * ‖Δ‖ * A * F) * (∑ j, ‖P U V j‖)) := by
  intro K D Y Z old
  have comm (i : Fin p) : P X W i * C = v i • R i - R i * H := by
    apply eq_sub_of_add_eq
    have hold := hOld i
    dsimp only at hold
    rw [fromBlocks_multiply] at hold
    ext r c
    exact congrArg (fun M => M (Sum.inl r) (Sum.inr c)) hold
  have eig (j : Fin ell) : (H + Δ) * P U V j = w j • P U V j := by
    rw [hH]; exact child_projectors U V w hVU j
  have res : ∑ j, P U V j = 1 := (sum_P U V).trans hUV
  have block := NLARootAssemblyProjectorCorrection.block_projector_sum v w (P X W) R
    (P U V) C H Δ σ A F hA hsep comm eig res hR hF
  have hs := actual_block_projectors v w X W U V C
  have hlocal : (∑ a, ‖P Y Z a‖) ≤ old + (1 + old + 2 * ‖Δ‖ * A * F) * (∑ j, ‖P U V j‖) := by
    rw [Fintype.sum_sum_type]
    simpa only [hs.1,hs.2,Y,Z,D,K,old] using block
  have hnorm (a) : ‖P (S * Y) (Z * J) a‖ ≤ (‖S‖ * ‖J‖) * ‖P Y Z a‖ := by
    rw [P_conjugate]
    calc _ ≤ (‖S‖ * ‖P Y Z a‖) * ‖J‖ := (Matrix.l2_opNorm_mul _ _).trans
             (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg J))
         _ = _ := by ring
  calc _ ≤ ∑ a, (‖S‖ * ‖J‖) * ‖P Y Z a‖ := Finset.sum_le_sum fun a _ => hnorm a
       _ ≤ _ := by rw [← Finset.mul_sum]; gcongr


/-- A retained eigenprojector in the triangular coordinates. The retained
columns of the old basis have zero trailing coordinates because they span
the leading invariant subspace. No triangularity of the inverse is assumed. -/
theorem retained_coordinates {p ell : ℕ} (v : Fin p → ℂ) (u : Fin ell → ℂ)
    (G X W : Matrix (Fin p) (Fin p) ℂ) (H Z V : Matrix (Fin ell) (Fin ell) ℂ)
    (C Y J : Matrix (Fin p) (Fin ell) ℂ) (K : Matrix (Fin ell) (Fin p) ℂ)
    (hWX : fromBlocks W J K V * fromBlocks X Y 0 Z = 1)
    (hB : fromBlocks G C 0 H = fromBlocks X Y 0 Z * diagonal (Sum.elim v u) * fromBlocks W J K V) :
    let R := fun i r c => X r i * J i c
    W * X = 1 ∧ X * W = 1 ∧ G = X * diagonal v * W ∧
      ∀ i, P (fromBlocks X Y 0 Z) (fromBlocks W J K V) (Sum.inl i) = fromBlocks (P X W i) (R i) 0 0 ∧
        fromBlocks (P X W i) (R i) 0 (0 : Matrix (Fin ell) (Fin ell) ℂ) * fromBlocks G C 0 H =
          v i • fromBlocks (P X W i) (R i) 0 0 := by
  intro R
  let oldX := fromBlocks X Y 0 Z
  let oldW := fromBlocks W J K V
  let val := Sum.elim v u
  have wx : W * X = 1 := by
    have h := hWX
    rw [fromBlocks_multiply, ← fromBlocks_one] at h
    simpa only [Matrix.toBlocks_fromBlocks₁₁,Matrix.mul_zero,add_zero] using congrArg Matrix.toBlocks₁₁ h
  have xw : X * W = 1 := mul_eq_one_comm.mp wx
  have inter : fromBlocks G C 0 H * oldX = oldX * diagonal val := by
    calc _ = (oldX * diagonal val) * (oldW * oldX) := by rw [hB]; simp only [oldX,oldW,val,Matrix.mul_assoc]
         _ = _ := by change _ * (fromBlocks W J K V * fromBlocks X Y 0 Z) = _; rw [hWX,Matrix.mul_one]
  have gx : G * X = X * diagonal v := by
    dsimp only [oldX, val] at inter
    rw [← fromBlocks_diagonal, fromBlocks_multiply, fromBlocks_multiply] at inter
    simpa using congrArg Matrix.toBlocks₁₁ inter
  have hg : G = X * diagonal v * W := by rw [← gx,Matrix.mul_assoc,xw,Matrix.mul_one]
  refine ⟨wx,xw,hg,?_⟩
  intro i
  have ho : P oldX oldW (Sum.inl i) = fromBlocks (P X W i) (R i) 0 0 := by
    ext r c
    cases r <;> cases c <;> simp [P,oldX,oldW,R,fromBlocks]
  refine ⟨ho,?_⟩
  rw [← ho]
  have act : oldW * fromBlocks G C 0 H = diagonal val * oldW := by
    calc _ = (oldW * oldX) * (diagonal val * oldW) := by rw [hB]; simp only [oldX,oldW,val,Matrix.mul_assoc]
         _ = _ := by change (fromBlocks W J K V * fromBlocks X Y 0 Z) * _ = _; rw [hWX,Matrix.one_mul]
  have hleft : P oldX oldW (Sum.inl i) * fromBlocks G C 0 H =
      P oldX (oldW * fromBlocks G C 0 H) (Sum.inl i) := by
    ext r c
    simp only [P,Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; ring
  rw [hleft,act]
  ext r c
  simp [P,diagonal_mul,val,mul_left_comm]

end NLARootAssemblyBasisProjectors

end
