module

public import SpectralRegularisation.Implementation.RootFactorErrorMergeWork
public import SpectralRegularisation.Implementation.FiniteRootProductSplitWork
public import SpectralRegularisation.Implementation.RootConfigurationWork
public import SpectralRegularisation.Implementation.ComplexProjectionMemoryWork

@[expose] public section

/-! Multiplicity-preserving interpretation of the actual concatenated child
arrays and source-precision error merge. FiniteRootProductSplit is attributed
reuse by /root/full_resolvents, separately reviewed before its selected proofs
were read. RootConfiguration and all coefficient bounds are checked reuse.
The functions here are ghost mathematical interpretations, not RAM opcodes. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFiniteAssembly
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAPolynomialCoefficientL1 NLARootFactorErrorMerge NLARootCircleNormalizationMath
  NLARootPrecisionProgram NLAComplexProjectionMemory
open scoped BigOperators Classical

def concatValues (m k : ℕ) (hk : k ≤ m) (a : Fin k→ℂ) (b : Fin (m-k)→ℂ) : Fin m→ℂ :=
  fun i=>if h:i.val<k then a ⟨i.val,h⟩ else b ⟨i.val-k,by omega⟩

theorem concat_prefix (m k : ℕ) (hk : k ≤ m) (a : Fin k→ℂ) (b : Fin (m-k)→ℂ) (i : Fin k) :
    concatValues m k hk a b (i.castLE hk)=a i := by
  simp [concatValues,i.isLt]

theorem concat_tail (m k : ℕ) (hk : k ≤ m) (a : Fin k→ℂ) (b : Fin (m-k)→ℂ) (j : Fin (m-k)) :
    concatValues m k hk a b ⟨k+j.val,by omega⟩=b j := by
  have hNot : ¬k+j.val<k := by omega
  simp [concatValues,hNot]

theorem concat_rootProduct (m k : ℕ) (hk : k ≤ m) (a : Fin k→ℂ) (b : Fin (m-k)→ℂ) :
    (∏ i,(X-C (concatValues m k hk a b i)))=(∏ i,(X-C (a i)))*(∏ j,(X-C (b j))) := by
  rw [NLAFiniteRootProductSplit.root_product_prefix_tail m k hk]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    rw [concat_prefix]
  · apply Finset.prod_congr rfl
    intro j hj
    rw [concat_tail]

theorem rootProduct_isRoot {k : ℕ} (a : Fin k→ℂ) (i : Fin k) :
    (∏ j,(X-C (a j))).IsRoot (a i) := by
  simp only [IsRoot,eval_prod,eval_sub,eval_X,eval_C]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

theorem monic_norm_three (k : ℕ) (F : ℂ[X]) (hMonic : F.Monic) (hDegree : F.natDegree=k)
    (hRoots : ∀ z : ℂ,F.IsRoot z → ‖z‖ ≤ 2) : coeffNorm F ≤ (3:ℝ)^k := by
  obtain ⟨a,hFactor⟩:=NLARootConfiguration.exists_monic_root_factorization F hMonic hDegree
  have ha : ∀ i,‖a i‖ ≤ 2 := by
    intro i
    apply hRoots
    rw [hFactor]
    exact rootProduct_isRoot a i
  rw [hFactor]
  exact rootProduct_norm_three a ha

theorem rescaled_child_error_parent (m b k : ℕ) (hk : k ≤ m) (F : ℂ[X]) (a : Fin k→ℂ)
    (hError : coeffNorm ((∏ i,(X-C (a i)))-normalizedCircle k 0 2 F) ≤
      (1/2:ℝ)^(precisionB m b)) :
    coeffNorm (F-(∏ i,(X-C (2*a i)))) ≤ childError m b := by
  have h:=rescaled_child_error F a (precisionB m b) hError
  have hPow : (2:ℝ)^k ≤ (2:ℝ)^m := pow_le_pow_right₀ (by norm_num) hk
  exact h.trans (mul_le_mul_of_nonneg_right hPow (by positivity))

theorem rescaled_children_merge (m b k : ℕ) (hk : k ≤ m) (p F G : ℂ[X])
    (hFMonic : F.Monic) (hFDegree : F.natDegree=k)
    (hGMonic : G.Monic) (hGDegree : G.natDegree=m-k)
    (hFRoots : ∀ z : ℂ,F.IsRoot z → ‖z‖ ≤ 2) (hGRoots : ∀ z : ℂ,G.IsRoot z → ‖z‖ ≤ 2)
    (a : Fin k→ℂ) (c : Fin (m-k)→ℂ)
    (hA : coeffNorm ((∏ i,(X-C (a i)))-normalizedCircle k 0 2 F) ≤ (1/2:ℝ)^(precisionB m b))
    (hC : coeffNorm ((∏ i,(X-C (c i)))-normalizedCircle (m-k) 0 2 G) ≤ (1/2:ℝ)^(precisionB m b))
    (hResidual : coeffNorm (p-F*G) ≤ (1/2:ℝ)^(b+3)) :
    coeffNorm ((∏ i,(X-C (concatValues m k hk (fun i=>2*a i) (fun i=>2*c i) i)))-p)<(1/2:ℝ)^b := by
  have hNF : coeffNorm F ≤ (3:ℝ)^m :=
    (monic_norm_three k F hFMonic hFDegree hFRoots).trans (pow_le_pow_right₀ (by norm_num) hk)
  have hNG : coeffNorm G ≤ (3:ℝ)^m :=
    (monic_norm_three (m-k) G hGMonic hGDegree hGRoots).trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le m k))
  have hEF:=rescaled_child_error_parent m b k hk F a hA
  have hEG:=rescaled_child_error_parent m b (m-k) (Nat.sub_le m k) G c hC
  rw [concat_rootProduct,coeffNorm_sub_comm]
  exact recursive_factor_error m b p F G _ _ hNF hNG hEF hEG hResidual

theorem reads_finRange_iff (m source : ℕ) (memory : ℕ→ℝ) (values : Fin m→ℂ) :
    ReadsComplex memory source ((List.finRange m).map values) ↔
      ∀ j (hj : j<m),readComplex memory source j=values ⟨j,hj⟩ := by
  have hGet (j : ℕ) (hj : j<m) : ((List.finRange m).map values).getD j 0=values ⟨j,hj⟩ := by
    simp [List.getD,hj]
  constructor
  · intro h j hj
    obtain ⟨hr,hi⟩:=h j (by simpa using hj)
    apply Complex.ext
    · simpa only [readComplex,hGet j hj] using hr
    · simpa only [readComplex,hGet j hj] using hi
  · intro h j hj
    have hBound : j<m := by simpa using hj
    have hz:=h j hBound
    refine ⟨?_,?_⟩
    · simpa only [readComplex,hGet j hBound] using congrArg Complex.re hz
    · simpa only [readComplex,hGet j hBound] using congrArg Complex.im hz

theorem readComplex_offset (memory : ℕ→ℝ) (out k j : ℕ) :
    readComplex memory (out+2*k) j=readComplex memory out (k+j) := by
  apply Complex.ext
  · change memory (out+2*k+2*j)=memory (out+2*(k+j))
    congr 1
    omega
  · change memory (out+2*k+2*j+1)=memory (out+2*(k+j)+1)
    congr 1
    omega

theorem concat_reads (m k out : ℕ) (hk : k ≤ m) (a : Fin k→ℂ) (b : Fin (m-k)→ℂ)
    (memory : ℕ→ℝ)
    (ha : ∀ j (hj : j<k),readComplex memory out j=a ⟨j,hj⟩)
    (hb : ∀ j (hj : j<m-k),readComplex memory (out+2*k) j=b ⟨j,hj⟩) :
    ReadsComplex memory out ((List.finRange m).map (concatValues m k hk a b)) := by
  apply (reads_finRange_iff m out memory _).mpr
  intro j hj
  by_cases hLeft : j<k
  · simpa [concatValues,hLeft] using ha j hLeft
  · have hTail : j-k<m-k := by omega
    have h:=hb (j-k) hTail
    rw [readComplex_offset,show k+(j-k)=j by omega] at h
    simpa [concatValues,hLeft] using h

end NLARootFiniteAssembly
end
