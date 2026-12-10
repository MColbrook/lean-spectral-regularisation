module

public import SpectralRegularisation.Implementation.BrentKungCriticalSetupWork

@[expose] public section

noncomputable section
namespace NLABrentKungCriticalData
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
 NLABrentKungCriticalProgram NLABrentKungCriticalSetup

theorem read_below_frame (initial final : MachineState) (source count lower upper : ℕ)
 (p : Polynomial ℂ) (hWords : ∀ i<count,readComplex initial.memory source i=p.coeff i)
 (hFrame : ∀ x,x<lower ∨ upper≤x → final.memory x=initial.memory x)
 (hBefore : source+2*count≤lower) :
 ∀ i<count,readComplex final.memory source i=p.coeff i := by
 intro i hi
 have hRe:=hFrame (source+2*i) (Or.inl (by omega))
 have hIm:=hFrame (source+2*i+1) (Or.inl (by omega))
 simpa only [readComplex,hRe,hIm] using hWords i hi

theorem memory_chain (initial middle final : MachineState) (B endpoint lower upper : ℕ)
 (hOld : ∀ x,x<B ∨ endpoint≤x → middle.memory x=initial.memory x)
 (hNew : ∀ x,x<lower ∨ upper≤x → final.memory x=middle.memory x)
 (hLower : B≤lower) (hUpper : upper≤endpoint) :
 ∀ x,x<B ∨ endpoint≤x → final.memory x=initial.memory x := by
 intro x hx
 exact (hNew x (by rcases hx with h|h;exact Or.inl (by omega);exact Or.inr (by omega))).trans (hOld x hx)

theorem support_mono (a b : ℕ) (p : Polynomial ℂ) (hab : a≤b)
 (hp : p.degree<(a : WithBot ℕ)) : p.degree<(b : WithBot ℕ) :=
 hp.trans_le (by exact_mod_cast hab)

theorem critical_support (P : ℕ) (f v : Polynomial ℂ)
 (hf : f.degree<(P : WithBot ℕ)) (hv : v.degree<(P : WithBot ℕ)) :
 (f.derivative*v-f*v.derivative).degree<((2*P-1 : ℕ) : WithBot ℕ) := by
 have product_support (a b : Polynomial ℂ) (ha : a.degree<(P : WithBot ℕ))
     (hb : b.degree<(P : WithBot ℕ)) : (a*b).degree<((2*P-1 : ℕ) : WithBot ℕ) := by
   by_cases ha0 : a=0
   · simp [ha0]
   by_cases hb0 : b=0
   · simp [hb0]
   rw [degree_eq_natDegree ha0] at ha
   rw [degree_eq_natDegree hb0] at hb
   have han : a.natDegree<P := by exact_mod_cast ha
   have hbn : b.natDegree<P := by exact_mod_cast hb
   rw [degree_eq_natDegree (mul_ne_zero ha0 hb0),natDegree_mul ha0 hb0]
   exact_mod_cast (show a.natDegree+b.natDegree<2*P-1 by omega)
 have hdf : f.derivative.degree<(P : WithBot ℕ) :=
   support_mono (P-1) P _ (Nat.sub_le _ _) (NLAPolynomialDerivativeProgram.derivative_degree_lt P f hf)
 have hdv : v.derivative.degree<(P : WithBot ℕ) :=
   support_mono (P-1) P _ (Nat.sub_le _ _) (NLAPolynomialDerivativeProgram.derivative_degree_lt P v hv)
 exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt_iff.mpr ⟨product_support _ _ hdf hv,product_support _ _ hf hdv⟩)

theorem layout_bounds (radix NF NV B : ℕ) :
 0<capacity NF NV ∧ NF≤capacity NF NV ∧ NV≤capacity NF NV ∧
 B+2*capacity NF NV≤vBase NF NV B ∧
 vBase NF NV B+2*capacity NF NV≤dFBase NF NV B ∧
 dFBase NF NV B+2*capacity NF NV≤dVBase NF NV B ∧
 dVBase NF NV B+2*capacity NF NV≤paddedDFBase NF NV B ∧
 paddedDFBase NF NV B+2*capacity NF NV≤paddedDVBase NF NV B ∧
 paddedDVBase NF NV B+2*capacity NF NV≤outputBase NF NV B ∧
 outputBase NF NV B≤workspaceEnd radix NF NV B := by
 simp only [capacity,vBase,dFBase,dVBase,paddedDFBase,paddedDVBase,outputBase,workspaceEnd]
 omega

end NLABrentKungCriticalData
