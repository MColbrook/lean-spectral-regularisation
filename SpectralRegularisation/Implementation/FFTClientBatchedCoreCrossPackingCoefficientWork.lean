module

/- Attributed source port of BatchedCoreCrossPackingCoefficientWork; original pinned source SHA256 bc4f0f0a49411c78a2d7fe9f4c2e06e3dc89dcd601fd79e7c3165c179fa54b2d. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreCrossPackingCallerWork

@[expose] public section

/-! Polynomial meanings of the ordinary copied words. Division by two below
only indexes a ghost polynomial family; the actual packing program uses
charged additions and multiplications and has no division instruction. -/
noncomputable section
namespace NLAFFTClientBatchedCoreCrossPackingCoefficient
open Polynomial DeterministicSpectralRegularisation
open NLABatchedPolynomialSplit NLAFFTClientBatchedCoreHalfSwapCoefficient
open NLAFFTClientBatchedCoreCrossPackingProgram NLAFFTClientBatchedCoreCrossPackingExecution

def leftChild (h : ℕ) (p : ℕ → ℂ[X]) (entry : ℕ) : ℂ[X] :=
  if entry%2=0 then low h (p (entry/2)) else high h (p (entry/2))

def rightChild (h : ℕ) (p : ℕ → ℂ[X]) (entry : ℕ) : ℂ[X] :=
  if entry%2=0 then high h (p (entry/2)) else low h (p (entry/2))

theorem copied_rows (before after : ℕ → ℝ) (source output E N : ℕ) (p : ℕ → ℂ[X])
    (hp : Rows before source E N p)
    (hCopy : ∀ z<2*N*E, after (output+z)=before (source+z)) : Rows after output E N p := by
  intro row hr i hi
  have hm := Nat.mul_le_mul_right N (show row+1 ≤ E by omega)
  rw [←hp row hr i hi]
  apply Complex.ext <;> simp only [NLAPolynomialDegree.readComplex]
  · exact hCopy (2*(row*N+i)) (by nlinarith only [hm,hi])
  · simpa only [Nat.add_assoc] using hCopy (2*(row*N+i)+1) (by nlinarith only [hm,hi])

theorem rows_leftChild (memory : ℕ → ℝ) (base E h : ℕ) (p : ℕ → ℂ[X])
    (hp : ∀ row<E, ∀ i<h,
      NLAPolynomialDegree.readComplex memory base ((2*row)*h+i)=(low h (p row)).coeff i ∧
      NLAPolynomialDegree.readComplex memory base ((2*row+1)*h+i)=(high h (p row)).coeff i) :
    Rows memory base (2*E) h (leftChild h p) := by
  intro q hq i hi
  have hd : q/2<E := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (by omega)
  have hm := Nat.mod_lt q (by decide : 0<2)
  have he := Nat.mod_add_div q 2
  by_cases h0 : q%2=0
  · have hq' : q=2*(q/2) := by omega
    change NLAPolynomialDegree.readComplex memory base (q*h+i)=(leftChild h p q).coeff i
    rw [leftChild,if_pos h0,show q*h+i=(2*(q/2))*h+i by rw [←hq']]
    exact (hp (q/2) hd i hi).1
  · have hq' : q=2*(q/2)+1 := by omega
    change NLAPolynomialDegree.readComplex memory base (q*h+i)=(leftChild h p q).coeff i
    rw [leftChild,if_neg h0,show q*h+i=(2*(q/2)+1)*h+i by rw [←hq']]
    exact (hp (q/2) hd i hi).2

theorem rows_rightChild (memory : ℕ → ℝ) (base E h : ℕ) (p : ℕ → ℂ[X])
    (hp : ∀ row<E, ∀ i<h,
      NLAPolynomialDegree.readComplex memory base ((2*row)*h+i)=(high h (p row)).coeff i ∧
      NLAPolynomialDegree.readComplex memory base ((2*row+1)*h+i)=(low h (p row)).coeff i) :
    Rows memory base (2*E) h (rightChild h p) := by
  intro q hq i hi
  have hd : q/2<E := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (by omega)
  have hm := Nat.mod_lt q (by decide : 0<2)
  have he := Nat.mod_add_div q 2
  by_cases h0 : q%2=0
  · have hq' : q=2*(q/2) := by omega
    change NLAPolynomialDegree.readComplex memory base (q*h+i)=(rightChild h p q).coeff i
    rw [rightChild,if_pos h0,show q*h+i=(2*(q/2))*h+i by rw [←hq']]
    exact (hp (q/2) hd i hi).1
  · have hq' : q=2*(q/2)+1 := by omega
    change NLAPolynomialDegree.readComplex memory base (q*h+i)=(rightChild h p q).coeff i
    rw [rightChild,if_neg h0,show q*h+i=(2*(q/2)+1)*h+i by rw [←hq']]
    exact (hp (q/2) hd i hi).2

theorem high_degree_lt (h : ℕ) (p : ℂ[X]) (hp : p.degree<((2*h:ℕ):WithBot ℕ)) :
    (high h p).degree<(h:WithBot ℕ) := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  rw [high_coeff]
  exact (degree_lt_iff_coeff_zero _ _).mp hp (h+i) (by omega)

theorem child_degrees (E h : ℕ) (p : ℕ → ℂ[X])
    (hp : ∀ q<E, (p q).degree<((2*h:ℕ):WithBot ℕ)) :
    (∀ q<2*E, (leftChild h p q).degree<(h:WithBot ℕ)) ∧
    (∀ q<2*E, (rightChild h p q).degree<(h:WithBot ℕ)) := by
  have hd (q : ℕ) (hq : q<2*E) : q/2<E :=
    (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (by omega)
  constructor <;> intro q hq
  · unfold leftChild
    split_ifs
    · exact low_degree_lt h _
    · exact high_degree_lt h _ (hp _ (hd q hq))
  · unfold rightChild
    split_ifs
    · exact high_degree_lt h _ (hp _ (hd q hq))
    · exact low_degree_lt h _

theorem executed_cross_polynomials (a b g h vs ws vo wo : ℕ) (s : MachineState)
    (pV pW : ℕ → ℂ[X]) (hV : Rows s.memory vs (a*g) (2*h) pV)
    (hW : Rows s.memory ws (b*g) (2*h) pW)
    (hVBefore : vs+4*h*(a*g) ≤ vo) (hWBefore : ws+4*h*(b*g) ≤ vo)
    (hOutputs : vo+4*h*(a*g) ≤ wo) (hpc : s.pc=0)
    (ha : s.indices 0=a) (hb : s.indices 1=b) (hg : s.indices 2=g) (hh : s.indices 3=h)
    (hvs : s.indices 15=vs) (hws : s.indices 16=ws)
    (hvo : s.indices 17=vo) (hwo : s.indices 18=wo) :
    ∃ ticks t, execute packingProgram ticks s=some t ∧ Halted packingProgram t ∧
      ticks ≤ 24*h*(a*g)+(b*g)*(24*h+26)+52 ∧
      Rows t.memory vo (a*(2*g)) h (leftChild h pV) ∧
      Rows t.memory wo (b*(2*g)) h (rightChild h pW) ∧
      t.indices 0=a ∧ t.indices 1=b ∧ t.indices 2=2*g ∧ t.indices 3=h ∧
      t.indices 15=vo ∧ t.indices 16=wo ∧
      (∀ z, (z<vo ∨ vo+4*h*(a*g) ≤ z) →
        (z<wo ∨ wo+4*h*(b*g) ≤ z) → t.memory z=s.memory z) ∧
      (∀ i, 12600 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ticks,t,he,halt,ht,hVCopy,hWSwap,h0,h1,h2,h3,h15,h16,hMem,hIdx,hReals⟩ :=
    packingProgram_correct a b g h vs ws vo wo s hVBefore hWBefore hOutputs hpc
      ha hb hg hh hvs hws hvo hwo
  have hCopied : Rows t.memory vo (a*g) (2*h) pV := by
    apply copied_rows s.memory t.memory vs vo (a*g) (2*h) pV hV
    have hCount : 2*(2*h)*(a*g)=4*h*(a*g) := by ring
    rw [hCount]
    exact hVCopy
  have hVL := rows_leftChild t.memory vo (a*g) h pV (unchanged_coefficients t.memory vo (a*g) h pV hCopied)
  have hWR := rows_rightChild t.memory wo (b*g) h pW (swapped_coefficients s.memory t.memory ws wo (b*g) h pW hW hWSwap)
  refine ⟨ticks,t,he,halt,ht,?_,?_,h0,h1,h2,h3,h15,h16,hMem,hIdx,hReals⟩
  · simpa only [show a*(2*g)=2*(a*g) by ring] using hVL
  · simpa only [show b*(2*g)=2*(b*g) by ring] using hWR

end NLAFFTClientBatchedCoreCrossPackingCoefficient
