module

public import SpectralRegularisation.Implementation.RootSeedHessenbergFourPassWork
public import SpectralRegularisation.Implementation.RootSeedHessenbergEmbeddedQualityWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergPair
open DeterministicSpectralRegularisation NLARootSeedPairCoefficients
open NLARootSeedSparsePair
open scoped Matrix.Norms.L2Operator

structure StepOutput (n : ℕ) (s f : MachineState) (p q col : Fin n) : Prop where
  count : f.indices 0=n
  hbase : f.indices 15=s.indices 15
  ubase : f.indices 16=s.indices 16
  vbase : f.indices 17=s.indices 17
  bits : f.indices 18=s.indices 18
  column : f.indices 19=s.indices 19
  first : f.indices 20=s.indices 20
  second : f.indices 21=s.indices 21
  left_inverse : coefficients f.registers 80*coefficients f.registers 68=1
  right_inverse : coefficients f.registers 68*coefficients f.registers 80=1
  left_norm : ‖coefficients f.registers 80‖ ≤ 1
  right_norm : ‖coefficients f.registers 68‖ ≤ 1+2*(1/2)^(s.indices 18)
  embedded_left_inverse : sparsePair p q (coefficients f.registers 80)*sparsePair p q (coefficients f.registers 68)=1
  embedded_right_inverse : sparsePair p q (coefficients f.registers 68)*sparsePair p q (coefficients f.registers 80)=1
  embedded_left_norm : ‖sparsePair p q (coefficients f.registers 80)‖ ≤ 1
  embedded_right_norm : ‖sparsePair p q (coefficients f.registers 68)‖ ≤ 1+2*(1/2)^(s.indices 18)
  hmatrix : matrixWords f.memory (s.indices 15) (n)=
    sparsePair p q (coefficients f.registers 80)*
      matrixWords s.memory (s.indices 15) (n)*sparsePair p q (coefficients f.registers 68)
  umatrix : matrixWords f.memory (s.indices 16) (n)=
    sparsePair p q (coefficients f.registers 80)*matrixWords s.memory (s.indices 16) (n)
  vmatrix : matrixWords f.memory (s.indices 17) (n)=
    matrixWords s.memory (s.indices 17) (n)*sparsePair p q (coefficients f.registers 68)
  annihilated : matrixWords f.memory (s.indices 15) (n) q col=0
  outside : ∀address,
    (address<s.indices 15 ∨ s.indices 15+2*(n*n) ≤ address) →
    (address<s.indices 16 ∨ s.indices 16+2*(n*n) ≤ address) →
    (address<s.indices 17 ∨ s.indices 17+2*(n*n) ≤ address) →
    f.memory address=s.memory address
  indices : ∀i, 48600 ≤ i → f.indices i=s.indices i
  reals : ∀r, 88 ≤ r → f.registers r=s.registers r

end NLARootSeedHessenbergPair
end
