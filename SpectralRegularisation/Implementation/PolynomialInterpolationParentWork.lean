module

/- An actual balanced weighted parent uses the existing two-product-and-sum
   ordinary-array program. All coefficients come from the real child rows. -/
public import SpectralRegularisation.Implementation.PolynomialInterpolationTreeAlgebraWork
public import SpectralRegularisation.Implementation.PolynomialProductTreeAlgebraWork
public import SpectralRegularisation.Implementation.ToomPolynomialRowMachineWork

@[expose] public section

noncomputable section
namespace NLAPolynomialInterpolationParent
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
open NLAPolynomialInterpolationTreeAlgebra NLAPolynomialProductTreeAlgebra

theorem productNode_eq_actual_tree (m : ℕ) (points : ℕ → ℂ) (h j : ℕ) :
    productNode m points h j = nodePolynomial m points h j := by
  induction h generalizing j with
  | zero =>
    by_cases hj : j<m <;> simp [productNode,nodePolynomial,NLAPolynomialProductTreeLeaf.leafPolynomial,hj]
  | succ h ih => simp only [productNode,nodePolynomial,ih]

theorem weighted_parent_in_caller (before after : Program) (stop : Instruction)
    (k m h j weightedLeft weightedRight productLeft productRight output : ℕ)
    (hk : 2 ≤ k) (points weights : ℕ → ℂ)
    (hWL : weightedLeft+2*(2^h+1) ≤ output) (hWR : weightedRight+2*(2^h+1) ≤ output)
    (hPL : productLeft+2*(2^h+1) ≤ output) (hPR : productRight+2*(2^h+1) ≤ output)
    (s : MachineState) (hpc : s.pc = before.length)
    (hCount : s.indices 1100 = 2^h+1) (hA : s.indices 1101 = weightedLeft)
    (hB : s.indices 1102 = productLeft) (hF : s.indices 1103 = productRight)
    (hG : s.indices 1104 = weightedRight) (hOutput : s.indices 1105 = output)
    (hWeightedLeft : ∀ i < 2^h+1, readComplex s.memory weightedLeft i =
      (weightedNode m points weights h (2*j)).coeff i)
    (hWeightedRight : ∀ i < 2^h+1, readComplex s.memory weightedRight i =
      (weightedNode m points weights h (2*j+1)).coeff i)
    (hProductLeft : ∀ i < 2^h+1, readComplex s.memory productLeft i =
      (nodePolynomial m points h (2*j)).coeff i)
    (hProductRight : ∀ i < 2^h+1, readComplex s.memory productRight i =
      (nodePolynomial m points h (2*j+1)).coeff i) :
    ∃ ticks final, execute (embedProgram before (NLAToomPolynomialRowMachine.concreteRowProgram k)
      after stop) ticks s = some final ∧
      (embedProgram before (NLAToomPolynomialRowMachine.concreteRowProgram k) after stop)[final.pc]? = some stop ∧
      (∀ i < 2^(h+1)+1, readComplex final.memory output i =
        (weightedNode m points weights (h+1) j).coeff i) ∧
      ticks ≤ 2*NLAToomRootExecution.rootClock k (2^h+1)+22*(2^(h+1)+1)+34 ∧
      (∀ z, z < output ∨ output+2*((4+67*k)*(2^h+1)) ≤ z → final.memory z = s.memory z) ∧
      (∀ r, 1120 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 32 ≤ r → final.registers r = s.registers r) := by
  have hWidth : ((2^h : ℕ) : WithBot ℕ) ≤ ((2^h+1 : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.le_succ (2^h)
  have hLeft := (weightedNode_degree m points weights h (2*j)).trans_le hWidth
  have hRight := (weightedNode_degree m points weights h (2*j+1)).trans_le hWidth
  obtain ⟨ticks,final,he,hStop,hp,hStride,hw,hm,hi,hr,ht⟩ :=
    NLAToomPolynomialRowMachine.concreteRowProgram_in_caller before after stop k hk
      (2^h+1) weightedLeft productLeft productRight weightedRight output (by positivity)
      hWL hPL hPR hWR
      (weightedNode m points weights h (2*j)) (nodePolynomial m points h (2*j))
      (nodePolynomial m points h (2*j+1)) (weightedNode m points weights h (2*j+1))
      hLeft (nodePolynomial_degree m points h (2*j))
      (nodePolynomial_degree m points h (2*j+1)) hRight
      s hpc hCount hA hB hF hG hOutput hWeightedLeft hProductLeft hProductRight hWeightedRight
  have hCapacity := NLAPolynomialProductTreeAlgebra.parent_capacity h
  rw [hCapacity] at hw ht
  refine ⟨ticks,final,he,hStop,?_,ht,hm,?_,hr⟩
  · intro i hi'
    rw [hw i hi']
    congr 1
    simp only [weightedNode,productNode_eq_actual_tree]
  · intro r hr'
    exact hi r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end NLAPolynomialInterpolationParent
