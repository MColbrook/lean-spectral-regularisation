module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Pure resultant specialization with every root occurrence retained.
The primary Mathlib result used here is Polynomial.resultant_eq_prod_eval
(and its multiplicativity), under the pinned Apache2.0 library. No resultant
algorithm, root oracle, executed cost or new library proof credit is claimed. -/
noncomputable section
set_option autoImplicit false
namespace NLARationalResultantProduct
open Polynomial

def valuePolynomial (M f v : Polynomial ℂ) : Polynomial ℂ :=
  (M.roots.map (fun z => X-C (f.eval z/v.eval z))).prod

def scale (D M f v : Polynomial ℂ) : ℂ :=
  (D.roots.map f.eval).prod*((-1:ℂ)^M.natDegree*(M.roots.map v.eval).prod)

theorem pencil_natDegree_le (f v : Polynomial ℂ) (n : ℕ)
    (hf : f.natDegree≤n) (hv : v.natDegree≤n) (t : ℂ) :
    (f-C t*v).natDegree≤n := by
  apply (natDegree_sub_le _ _).trans
  apply max_le hf
  exact (natDegree_mul_le).trans (by simpa using hv)

theorem eval_valuePolynomial (M f v : Polynomial ℂ) (t : ℂ) :
    (valuePolynomial M f v).eval t=(M.roots.map (fun z => t-f.eval z/v.eval z)).prod := by
  simp [valuePolynomial,eval_multiset_prod,Multiset.map_map]

theorem denominator_ne_zero (M v : Polynomial ℂ) (hCop : IsCoprime M v)
    (z : ℂ) (hRoot : M.IsRoot z) : v.eval z≠0 := by
  rcases hCop with ⟨a,b,h⟩
  intro hv
  have he:=congrArg (fun p : Polynomial ℂ => p.eval z) h
  simp only [eval_add,eval_mul,eval_one] at he
  have hm : M.eval z=0:=hRoot
  simp [hm,hv] at he

theorem product_eval_ne_zero (p q : Polynomial ℂ) (hp : p≠0)
    (h : ∀ z,p.IsRoot z → q.eval z≠0) : (p.roots.map q.eval).prod≠0 := by
  apply Multiset.prod_ne_zero
  intro hz
  rcases Multiset.mem_map.mp hz with ⟨z,hz,he⟩
  exact h z ((mem_roots hp).mp hz) he

theorem removed_numerator_ne_zero_of_factor (W D M f v : Polynomial ℂ)
    (hFactor : W=D*M) (hRemoved : ∀ z,D.IsRoot z → v.IsRoot z)
    (hNo : ¬∃ z,W.IsRoot z ∧ f.IsRoot z ∧ v.IsRoot z)
    (z : ℂ) (hz : D.IsRoot z) : f.eval z≠0 := by
  intro hf
  apply hNo
  refine ⟨z,?_,hf,hRemoved z hz⟩
  change W.eval z=0
  rw [hFactor,eval_mul]
  have hd : D.eval z=0:=hz
  rw [hd,zero_mul]

theorem scale_ne_zero (W D M f v : Polynomial ℂ) (hD : D.Monic) (hM : M.Monic)
    (hFactor : W=D*M) (hRemoved : ∀ z,D.IsRoot z → v.IsRoot z)
    (hCop : IsCoprime M v) (hNo : ¬∃ z,W.IsRoot z ∧ f.IsRoot z ∧ v.IsRoot z) :
    scale D M f v≠0 := by
  unfold scale
  apply mul_ne_zero
  · exact product_eval_ne_zero D f hD.ne_zero
      (removed_numerator_ne_zero_of_factor W D M f v hFactor hRemoved hNo)
  · exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (product_eval_ne_zero M v hM.ne_zero (denominator_ne_zero M v hCop))

theorem monic_factor_resultant (W D M Q : Polynomial ℂ) (hD : D.Monic) (hM : M.Monic)
    (hFactor : W=D*M) (n : ℕ) (hn : Q.natDegree≤n) :
    W.resultant Q W.natDegree n=(D.roots.map Q.eval).prod*(M.roots.map Q.eval).prod := by
  rw [hFactor,natDegree_mul hD.ne_zero hM.ne_zero,resultant_mul_left D M Q n hn]
  rw [resultant_eq_prod_eval D Q n hn (IsAlgClosed.splits D),
    resultant_eq_prod_eval M Q n hn (IsAlgClosed.splits M)]
  simp [hD.leadingCoeff,hM.leadingCoeff]

theorem removed_pencil_product (D f v : Polynomial ℂ) (hD : D.Monic)
    (hRemoved : ∀ z,D.IsRoot z → v.IsRoot z) (t : ℂ) :
    (D.roots.map (fun z => (f-C t*v).eval z)).prod=(D.roots.map f.eval).prod := by
  congr 1
  apply Multiset.map_congr rfl
  intro z hz
  have hv : v.eval z=0:=hRemoved z ((mem_roots hD.ne_zero).mp hz)
  simp [hv]

theorem negative_denominator_product (M v : Polynomial ℂ) :
    (M.roots.map (fun z => -v.eval z)).prod=
      (-1:ℂ)^M.natDegree*(M.roots.map v.eval).prod := by
  calc
    _=(M.roots.map (fun z => (-1:ℂ)*v.eval z)).prod := by simp
    _=(M.roots.map (fun _ => (-1:ℂ))).prod*(M.roots.map v.eval).prod := Multiset.prod_map_mul
    _=_ := by simp [←(IsAlgClosed.splits M).natDegree_eq_card_roots]

theorem quotient_pencil_product (M f v : Polynomial ℂ) (hM : M.Monic)
    (hCop : IsCoprime M v) (t : ℂ) :
    (M.roots.map (fun z => (f-C t*v).eval z)).prod=
      ((-1:ℂ)^M.natDegree*(M.roots.map v.eval).prod)*(valuePolynomial M f v).eval t := by
  calc
    _=(M.roots.map (fun z => (-v.eval z)*(t-f.eval z/v.eval z))).prod := by
      congr 1
      apply Multiset.map_congr rfl
      intro z hz
      have hv:=denominator_ne_zero M v hCop z ((mem_roots hM.ne_zero).mp hz)
      simp only [eval_sub,eval_mul,eval_C]
      field_simp [hv]
      ring
    _=(M.roots.map (fun z => -v.eval z)).prod*
        (M.roots.map (fun z => t-f.eval z/v.eval z)).prod := Multiset.prod_map_mul
    _=_ := by rw [negative_denominator_product,eval_valuePolynomial]

theorem resultant_identity (W D M f v : Polynomial ℂ) (hD : D.Monic) (hM : M.Monic)
    (hFactor : W=D*M) (hRemoved : ∀ z,D.IsRoot z → v.IsRoot z)
    (hCop : IsCoprime M v) (n : ℕ) (hf : f.natDegree≤n) (hv : v.natDegree≤n) (t : ℂ) :
    W.resultant (f-C t*v) W.natDegree n=scale D M f v*(valuePolynomial M f v).eval t := by
  rw [monic_factor_resultant W D M (f-C t*v) hD hM hFactor n (pencil_natDegree_le f v n hf hv t),
    removed_pencil_product D f v hD hRemoved t,quotient_pencil_product M f v hM hCop t]
  simp only [scale]
  ring

theorem exists_nonzero_scale (W D M f v : Polynomial ℂ) (hD : D.Monic) (hM : M.Monic)
    (hFactor : W=D*M) (hRemoved : ∀ z,D.IsRoot z → v.IsRoot z)
    (hCop : IsCoprime M v) (hNo : ¬∃ z,W.IsRoot z ∧ f.IsRoot z ∧ v.IsRoot z)
    (n : ℕ) (hf : f.natDegree≤n) (hv : v.natDegree≤n) :
    ∃ cScale : ℂ,cScale≠0 ∧ ∀ t : ℂ,W.resultant (f-C t*v) W.natDegree n=
      cScale*(valuePolynomial M f v).eval t := by
  exact ⟨scale D M f v,scale_ne_zero W D M f v hD hM hFactor hRemoved hCop hNo,
    resultant_identity W D M f v hD hM hFactor hRemoved hCop n hf hv⟩


/-- A supplied mathematical factorization is used only to rewrite the canonical
occurrence polynomial into the finite rootPolynomial convention. Repeated
entries and the empty factorization are allowed. -/
theorem valuePolynomial_fin {m : ℕ} (roots : Fin m→ℂ) (M f v : Polynomial ℂ)
    (hRoots : M=∏ i,(X-C (roots i))) :
    valuePolynomial M f v=∏ i,(X-C (f.eval (roots i)/v.eval (roots i))) := by
  classical
  let ms : Multiset ℂ := (Finset.univ : Finset (Fin m)).val.map roots
  have hp : (ms.map (fun z => X-C z)).prod=∏ i,(X-C (roots i)) := by
    dsimp only [ms]
    rw [Multiset.map_map]
    rfl
  have hm : M.roots=ms := by
    rw [hRoots,←hp,roots_multiset_prod_X_sub_C]
  unfold valuePolynomial
  rw [hm]
  dsimp only [ms]
  rw [Multiset.map_map]
  rfl

theorem exists_nonzero_scale_fin {m : ℕ} (roots : Fin m→ℂ)
    (W D M f v : Polynomial ℂ) (hD : D.Monic) (hM : M.Monic)
    (hFactor : W=D*M) (hRemoved : ∀ z,D.IsRoot z → v.IsRoot z)
    (hCop : IsCoprime M v) (hNo : ¬∃ z,W.IsRoot z ∧ f.IsRoot z ∧ v.IsRoot z)
    (hRoots : M=∏ i,(X-C (roots i)))
    (n : ℕ) (hf : f.natDegree≤n) (hv : v.natDegree≤n) :
    ∃ cScale : ℂ,cScale≠0 ∧ ∀ t : ℂ,W.resultant (f-C t*v) W.natDegree n=
      cScale*(∏ i,(X-C (f.eval (roots i)/v.eval (roots i)))).eval t := by
  obtain ⟨cScale,hc,ht⟩:=exists_nonzero_scale W D M f v hD hM hFactor hRemoved hCop hNo n hf hv
  refine ⟨cScale,hc,?_⟩
  intro t
  simpa only [valuePolynomial_fin roots M f v hRoots] using ht t


/-- A common zero makes every specialization vanish, with a fixed nominal
second degree and without a monicity or distinct-root assumption. -/
theorem common_root_resultant_zero (W f v : Polynomial ℂ) (hW : W≠0)
    (z : ℂ) (hRoot : W.IsRoot z) (hF : f.IsRoot z) (hV : v.IsRoot z)
    (n : ℕ) (hf : f.natDegree≤n) (hv : v.natDegree≤n) (t : ℂ) :
    W.resultant (f-C t*v) W.natDegree n=0 := by
  rw [resultant_eq_prod_eval W (f-C t*v) n (pencil_natDegree_le f v n hf hv t) (IsAlgClosed.splits W)]
  have hp : (W.roots.map (fun w => (f-C t*v).eval w)).prod=0 := by
    apply Multiset.prod_eq_zero
    apply Multiset.mem_map.mpr
    refine ⟨z,(mem_roots hW).mpr hRoot,?_⟩
    have hfz : f.eval z=0:=hF
    have hvz : v.eval z=0:=hV
    simp [hfz,hvz]
  rw [hp,mul_zero]

/-- Degree padding is explicit: scaling the first polynomial contributes a^n,
where n is the fixed nominal second degree, including specialization drops. -/
theorem resultant_nonmonic_transport (raw W Q : Polynomial ℂ) (hRaw : raw≠0)
    (hFactor : raw=C raw.leadingCoeff*W) (n : ℕ) :
    raw.resultant Q raw.natDegree n=raw.leadingCoeff^n*W.resultant Q W.natDegree n := by
  have hLC : raw.leadingCoeff≠0:=leadingCoeff_ne_zero.mpr hRaw
  have hd : raw.natDegree=W.natDegree := by
    rw [hFactor,natDegree_C_mul hLC]
  rw [hd]
  conv_lhs => rw [hFactor,resultant_C_mul_left]

theorem exists_nonzero_scale_nonmonic (raw W D M f v : Polynomial ℂ)
    (hRaw : raw≠0) (hNormalize : raw=C raw.leadingCoeff*W)
    (hD : D.Monic) (hM : M.Monic) (hFactor : W=D*M)
    (hRemoved : ∀ z,D.IsRoot z → v.IsRoot z) (hCop : IsCoprime M v)
    (hNo : ¬∃ z,raw.IsRoot z ∧ f.IsRoot z ∧ v.IsRoot z)
    (n : ℕ) (hf : f.natDegree≤n) (hv : v.natDegree≤n) :
    ∃ cScale : ℂ,cScale≠0 ∧ ∀ t : ℂ,raw.resultant (f-C t*v) raw.natDegree n=
      cScale*(valuePolynomial M f v).eval t := by
  have hNoW : ¬∃ z,W.IsRoot z ∧ f.IsRoot z ∧ v.IsRoot z := by
    rintro ⟨z,hz,hfz,hvz⟩
    apply hNo
    refine ⟨z,?_,hfz,hvz⟩
    change raw.eval z=0
    rw [hNormalize,eval_mul]
    have hwz : W.eval z=0:=hz
    rw [hwz,mul_zero]
  obtain ⟨c,hc,ht⟩:=exists_nonzero_scale W D M f v hD hM hFactor hRemoved hCop hNoW n hf hv
  refine ⟨raw.leadingCoeff^n*c,mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hRaw)) hc,?_⟩
  intro t
  rw [resultant_nonmonic_transport raw W (f-C t*v) hRaw hNormalize n,ht t]
  ring

theorem exists_nonzero_scale_nonmonic_fin {m : ℕ} (roots : Fin m→ℂ)
    (raw W D M f v : Polynomial ℂ) (hRaw : raw≠0)
    (hNormalize : raw=C raw.leadingCoeff*W) (hD : D.Monic) (hM : M.Monic)
    (hFactor : W=D*M) (hRemoved : ∀ z,D.IsRoot z → v.IsRoot z)
    (hCop : IsCoprime M v) (hNo : ¬∃ z,raw.IsRoot z ∧ f.IsRoot z ∧ v.IsRoot z)
    (hRoots : M=∏ i,(X-C (roots i)))
    (n : ℕ) (hf : f.natDegree≤n) (hv : v.natDegree≤n) :
    ∃ cScale : ℂ,cScale≠0 ∧ ∀ t : ℂ,raw.resultant (f-C t*v) raw.natDegree n=
      cScale*(∏ i,(X-C (f.eval (roots i)/v.eval (roots i)))).eval t := by
  obtain ⟨c,hc,ht⟩:=exists_nonzero_scale_nonmonic raw W D M f v hRaw hNormalize hD hM hFactor hRemoved hCop hNo n hf hv
  refine ⟨c,hc,?_⟩
  intro t
  simpa only [valuePolynomial_fin roots M f v hRoots] using ht t

end NLARationalResultantProduct
end
