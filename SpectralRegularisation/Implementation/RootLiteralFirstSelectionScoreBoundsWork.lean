module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionDataWork

@[expose] public section

/-! Current physical seed score bounds. The rectangular entry/operator-norm
lemma is an attributed verbatim proof port from ResolventVectorNormLowerWork
lines11--20, with zero repeated mathematical credit. Its old standalone
module is absent from this modern checked import profile. Both statistics
are ordinary column/row squared norms; there is no pairing denominator since
the exact current reference inverse has pairing one. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralFirstSelection
open DeterministicSpectralRegularisation NLARootLocalStagePotential WithLp Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem entry_operator_bound {r s : ℕ}
    (A : Matrix (Fin r) (Fin s) ℂ) (i : Fin r) (j : Fin s) : ‖A i j‖ ≤ ‖A‖ := by
  let v : EuclideanSpace ℂ (Fin s) := toLp 2 (Pi.single j (1 : ℂ))
  calc
    ‖A i j‖ = ‖(toLp 2 (A *ᵥ Pi.single j (1 : ℂ)) : EuclideanSpace ℂ (Fin r)) i‖ := by
      simp [Matrix.mulVec_single_one, Matrix.col_apply]
    _ ≤ ‖(toLp 2 (A *ᵥ Pi.single j (1 : ℂ)) : EuclideanSpace ℂ (Fin r))‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖A‖ * ‖v‖ := Matrix.l2_opNorm_mulVec A v
    _ = ‖A‖ := by simp [v]

theorem finite_square_sum_bound {n : ℕ} (f : Fin n→ℂ) (cap : ℝ)
    (hf : ∀ i,‖f i‖ ≤ cap) :
    (∑ i : Fin n,Complex.normSq (f i)) ≤ (n:ℝ)*cap^2 := by
  calc
    _ ≤ ∑ _i : Fin n,cap^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hf i) 2
    _ = (n:ℝ)*cap^2 := by simp

theorem reference_squares {n : ℕ} {A : CMatrix n} {delta : ℝ}
    {p : Parameters} {s : MachineState} (h : Reference n A delta p s) (i : Fin n) :
    0 ≤ columnSquare n s i ∧ 0 ≤ rowSquare n s i ∧
      columnSquare n s i ≤ (n:ℝ)*(H p)^2 ∧ rowSquare n s i ≤ (n:ℝ)*(H p)^2 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold columnSquare
    exact Finset.sum_nonneg (fun k _=>Complex.normSq_nonneg _)
  · unfold rowSquare
    exact Finset.sum_nonneg (fun k _=>Complex.normSq_nonneg _)
  · exact finite_square_sum_bound (fun k=>matrix n s 120002 k i) (H p)
      (fun k=>(entry_operator_bound _ k i).trans h.individual.1)
  · exact finite_square_sum_bound (fun k=>matrix n s 120003 i k) (H p)
      (fun k=>(entry_operator_bound _ i k).trans h.individual.2)

theorem reference_gap_inverse_square {n : ℕ} {A : CMatrix n} {delta : ℝ}
    {p : Parameters} {s : MachineState} (hn : 2 ≤ n)
    (h : Reference n A delta p s) (i : Fin n) :
    0 < NLAIndividualReferenceSelector.gapSq n s.memory (s.indices 120004) i.val ∧
      (NLAIndividualReferenceSelector.gapSq n s.memory (s.indices 120004) i.val)⁻¹ ≤ (H p)^2 := by
  obtain ⟨_,⟨j,hj,hji,hg⟩,_⟩:=
    NLAIndividualReferenceSelector.gapSq_attained n hn s.memory (s.indices 120004) i.val i.isLt
  have hij : i ≠ (⟨j,hj⟩ : Fin n) := by
    intro he
    exact hji (congrArg Fin.val he).symm
  have hnz : nodes n s i-nodes n s ⟨j,hj⟩ ≠ 0 :=
    sub_ne_zero.mpr (fun he=>hij (h.injective he))
  have hnorm : 0 < ‖nodes n s i-nodes n s ⟨j,hj⟩‖ := norm_pos_iff.mpr hnz
  have hEq : NLAIndividualReferenceSelector.gapSq n s.memory (s.indices 120004) i.val=
      ‖nodes n s i-nodes n s ⟨j,hj⟩‖^2 := by
    exact hg.trans (Complex.normSq_eq_norm_sq _)
  rw [hEq,←inv_pow]
  exact ⟨sq_pos_of_pos hnorm,
    pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (h.inverse_node_gap i ⟨j,hj⟩ hij) 2⟩

theorem reference_score_bound {n : ℕ} {A : CMatrix n} {delta : ℝ}
    {p : Parameters} {s : MachineState} (hn : 2 ≤ n) (h : Reference n A delta p s)
    (hNodes : s.indices 114001=s.indices 120004)
    (ha : ∀ i : Fin n,s.memory (s.indices 114002+2*i.val)=columnSquare n s i)
    (hb : ∀ i : Fin n,s.memory (s.indices 114003+2*i.val)=rowSquare n s i) (i : Fin n) :
    0 ≤ NLAIndividualReferenceSelector.score s i.val ∧
      NLAIndividualReferenceSelector.score s i.val ≤ (n:ℝ)^2*(H p)^6 := by
  obtain ⟨hCol,hRow,hColCap,hRowCap⟩:=reference_squares h i
  obtain ⟨hGap,hInv⟩:=reference_gap_inverse_square hn h i
  let g:=NLAIndividualReferenceSelector.gapSq n s.memory (s.indices 120004) i.val
  have hValue : NLAIndividualReferenceSelector.score s i.val=
      (columnSquare n s i*rowSquare n s i)*g⁻¹ := by
    unfold NLAIndividualReferenceSelector.score
    rw [h.dimension,hNodes]
    dsimp only
    rw [if_neg (ne_of_gt hGap),ha i,hb i,div_eq_mul_inv]
  rw [hValue]
  refine ⟨mul_nonneg (mul_nonneg hCol hRow) (inv_nonneg.mpr (le_of_lt hGap)),?_⟩
  calc
    _ ≤ (((n:ℝ)*(H p)^2)*((n:ℝ)*(H p)^2))*(H p)^2 :=
      mul_le_mul (mul_le_mul hColCap hRowCap hRow (by positivity)) hInv
        (inv_nonneg.mpr (le_of_lt hGap)) (by positivity)
    _ = (n:ℝ)^2*(H p)^6 := by ring

theorem reference_ratio_bound {n : ℕ} {A : CMatrix n} {delta : ℝ}
    {p : Parameters} {s : MachineState} (hN : p.n=n) (h : Reference n A delta p s)
    (hNodes : s.indices 114001=s.indices 120004) (hr : s.registers 114000=p.radius)
    (ha : ∀ i : Fin n,s.memory (s.indices 114002+2*i.val)=columnSquare n s i)
    (hb : ∀ i : Fin n,s.memory (s.indices 114003+2*i.val)=rowSquare n s i) (i : Fin n) :
    NLAIndividualReferenceSelector.ratioSq s i.val ≤ (H p)^6 := by
  have hn : 2 ≤ n := by rw [←hN];exact p.order
  have hnpos : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  obtain ⟨hPos,hScore⟩:=reference_score_bound hn h hNodes ha hb i
  have hd : p.delta^2 ≤ 1 := by nlinarith [p.delta_positive,p.delta_half]
  have hRadius : p.radius^2 ≤ 1 := (radius_square_coarse p).trans
    ((div_le_one (by positivity)).2 (hd.trans (by norm_num : (1:ℝ) ≤ (2:ℝ)^40)))
  have hNum : p.radius^2*NLAIndividualReferenceSelector.score s i.val ≤ (n:ℝ)^2*(H p)^6 := by
    simpa only [one_mul] using mul_le_mul hRadius hScore hPos (by positivity)
  have hWide : (n:ℝ)^2*(H p)^6 ≤ (H p)^6*((2:ℝ)^32*(n:ℝ)^2) := by
    calc
      _ ≤ (2:ℝ)^32*((n:ℝ)^2*(H p)^6) :=
        le_mul_of_one_le_left (by positivity) (by norm_num)
      _ = _ := by ring
  unfold NLAIndividualReferenceSelector.ratioSq
  rw [h.dimension,hr]
  exact (div_le_iff₀ (by positivity : 0<(2:ℝ)^32*(n:ℝ)^2)).2 (hNum.trans hWide)

theorem fold_max_upper (f : ℕ→ℝ) (l : List ℕ) (B a : ℝ)
    (ha : a ≤ B) (hf : ∀ i,i∈l → f i ≤ B) :
    l.foldl (fun best i=>max best (f i)) a ≤ B := by
  induction l generalizing a with
  | nil => exact ha
  | cons i l ih =>
    exact ih _ (max_le ha (hf i (by simp))) (fun j hj=>hf j (by simp [hj]))

end NLARootLiteralFirstSelection
end
