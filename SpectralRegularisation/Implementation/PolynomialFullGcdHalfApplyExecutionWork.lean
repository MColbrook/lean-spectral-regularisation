module

public import SpectralRegularisation.Implementation.PolynomialFullGcdHalfPairWork

@[expose] public section

/-! Actual canonical HGCD transform application: all output-degree,
nonzero and degree-order guards of the generic matrix client are derived.
The ordinary transform buffer is supplied here; the next raw composition
computes it rather than assuming that buffer. -/

noncomputable section
namespace NLAPolynomialFullGcdHalfApplyExecution
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLAPolynomialHalfGcdAlgebra
open NLAPolynomialFullGcdApplyProgram NLAPolynomialFullGcdStep NLAPolynomialFullGcdHalfPair
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAResultantScalarFactorMachine (word)

theorem half_applyProgram_correct (radix P m t matrix sourceF sourceG frontier : ℕ)
    (hk : 2 ≤ radix) (hP : 0 < P) (hm : m ≤ P) (ht : t ≤ P)
    (f g : Polynomial ℂ) (hNonzero : f ≠ 0) (hInputOrder : g.natDegree ≤ f.natDegree)
    (hPcount : P = f.natDegree+1)
    (ha : (halfTransform f g).a.degree < (t : WithBot ℕ)) (hb : (halfTransform f g).b.degree < (t : WithBot ℕ))
    (hc : (halfTransform f g).c.degree < (t : WithBot ℕ)) (hd : (halfTransform f g).d.degree < (t : WithBot ℕ))
    (hf : f.degree < (P : WithBot ℕ)) (hg : g.degree < (m : WithBot ℕ))
    (hMatrix : matrix+8*t ≤ frontier) (hF : sourceF+2*P ≤ frontier) (hG : sourceG+2*m ≤ frontier)
    (initial : MachineState) (hpc : initial.pc = 0)
    (h0 : initial.indices 0 = t) (h15 : initial.indices 15 = matrix)
    (h17 : initial.indices 17 = frontier) (h18 : initial.indices 18 = P) (h19 : initial.indices 19 = m)
    (hFS : initial.indices 12000 = sourceF) (hGS : initial.indices 12001 = sourceG)
    (hTWords : TransformWords initial.memory matrix t (halfTransform f g))
    (hFWords : ∀ i < P,readComplex initial.memory sourceF i = f.coeff i)
    (hGWords : ∀ i < m,readComplex initial.memory sourceG i = g.coeff i) :
    let stride := (4+67*radix)*P
    let C := (act (halfTransform f g) f g).1
    let D := (act (halfTransform f g) f g).2
    ∃ ticks final,execute (applyProgram radix) ticks initial = some final ∧ Halted (applyProgram radix) final ∧
      final.indices 0 = C.natDegree+1 ∧ final.indices 1 = (if D = 0 then 0 else D.natDegree+1) ∧
      final.indices 0 ≤ 2*P-1 ∧ final.indices 1 ≤ 2*P-1 ∧ final.indices 1 ≤ final.indices 0 ∧
      final.indices 15 = frontier+12*P ∧ final.indices 16 = frontier+12*P+2*stride ∧
      final.indices 17 = frontier+12*P+4*stride ∧ final.indices 18 = matrix ∧ final.indices 19 = t ∧
      (∀ i < 2*P-1,readComplex final.memory (final.indices 15) i = C.coeff i) ∧
      (∀ i < 2*P-1,readComplex final.memory (final.indices 16) i = D.coeff i) ∧
      word final 34 35 = C.leadingCoeff ∧ word final 38 39 = D.leadingCoeff ∧
      (∀ x,x < frontier ∨ frontier+12*P+4*stride ≤ x → final.memory x = initial.memory x) ∧
      (∀ i,12020 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i,40 ≤ i → final.registers i = initial.registers i) ∧
      ticks ≤ 4*NLAToomRootExecution.rootClock radix P+250*P+439 := by
  have nonzero : (act (halfTransform f g) f g).1 ≠ 0 := half_first_nonzero f g hNonzero
  have order : (act (halfTransform f g) f g).2.natDegree ≤ (act (halfTransform f g) f g).1.natDegree := half_pair_order f g
  have degrees := half_pair_scan_degrees f g hInputOrder
  have first : (act (halfTransform f g) f g).1.degree < ((2*P-1:ℕ):WithBot ℕ) := by
    simpa only [hPcount,halfPair] using degrees.1
  have second : (act (halfTransform f g) f g).2.degree < ((2*P-1:ℕ):WithBot ℕ) := by
    simpa only [hPcount,halfPair] using degrees.2
  exact NLAPolynomialFullGcdApplyExecution.applyProgram_correct radix P m t matrix sourceF sourceG frontier
    hk hP hm ht (halfTransform f g) f g ha hb hc hd hf hg nonzero order first second
    hMatrix hF hG initial hpc h0 h15 h17 h18 h19 hFS hGS hTWords hFWords hGWords

end NLAPolynomialFullGcdHalfApplyExecution
end
