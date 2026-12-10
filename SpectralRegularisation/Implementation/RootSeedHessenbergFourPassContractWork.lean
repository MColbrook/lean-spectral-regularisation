module

public import SpectralRegularisation.Implementation.RootSeedHessenbergMemoryWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergPair
open DeterministicSpectralRegularisation
open NLARootSeedPairCoefficients NLARootSeedRowColumnMix

def fourPassSources : List Program := [
  rowSetupProgram 48001,NLARootComplexPairMix.mixProgram,
  rowSetupProgram 48002,NLARootComplexPairMix.mixProgram,transposeRightProgram,
  columnSetupProgram 48001,NLARootComplexPairMix.mixProgram,
  columnSetupProgram 48003,NLARootComplexPairMix.mixProgram,restoreProgram]

structure FourPassOutput (seed s f : MachineState) (p q : Fin (seed.indices 0)) : Prop where
  cache : Cache seed f
  count : f.indices 0=seed.indices 0
  hbase : f.indices 15=seed.indices 15
  ubase : f.indices 16=seed.indices 16
  vbase : f.indices 17=seed.indices 17
  bits : f.indices 18=seed.indices 18
  column : f.indices 19=seed.indices 19
  first : f.indices 20=seed.indices 20
  second : f.indices 21=seed.indices 21
  saved_left : coefficients f.registers 80=coefficients s.registers 60
  saved_right : coefficients f.registers 68=coefficients s.registers 68
  hmatrix : matrixWords f.memory (seed.indices 15) (seed.indices 0)=
    mixColumns p q (coefficients s.registers 68)
      (mixRows p q (coefficients s.registers 60) (matrixWords s.memory (seed.indices 15) (seed.indices 0)))
  umatrix : matrixWords f.memory (seed.indices 16) (seed.indices 0)=
    mixRows p q (coefficients s.registers 60) (matrixWords s.memory (seed.indices 16) (seed.indices 0))
  vmatrix : matrixWords f.memory (seed.indices 17) (seed.indices 0)=
    mixColumns p q (coefficients s.registers 68) (matrixWords s.memory (seed.indices 17) (seed.indices 0))
  outside : ∀address,
    (address<seed.indices 15 ∨ seed.indices 15+2*(seed.indices 0*seed.indices 0) ≤ address) →
    (address<seed.indices 16 ∨ seed.indices 16+2*(seed.indices 0*seed.indices 0) ≤ address) →
    (address<seed.indices 17 ∨ seed.indices 17+2*(seed.indices 0*seed.indices 0) ≤ address) →
    f.memory address=s.memory address
  indices : ∀i, 48600 ≤ i → f.indices i=s.indices i
  reals : ∀r, ((10 ≤ r ∧ r<60) ∨ 68 ≤ r) → f.registers r=s.registers r

end NLARootSeedHessenbergPair
end
