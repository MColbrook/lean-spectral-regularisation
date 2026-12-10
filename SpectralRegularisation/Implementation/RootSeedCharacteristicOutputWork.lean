module

public import SpectralRegularisation.Implementation.RootSeedCharacteristicFinalWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCharacteristicMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

structure Output (q R : ℕ) (s f : MachineState)
    (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))) : Prop where
  seed : NLARootSeedBasisMachine.Output q R {run captureAssignments s with pc:=0} f pairs
  ebase : f.indices 25=coefficientBase s
  pbase : f.indices 26=tableBase s
  coefficients : ∀j, j ≤ s.indices 0 →
    NLAPolynomialDegree.readComplex f.memory (f.indices 26) j=
      (Matrix.charpoly (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 23) f.memory)).coeff j
  indices : ∀k, 65100 ≤ k → f.indices k=s.indices k
  reals : ∀k, 89 ≤ k → f.registers k=s.registers k

end NLARootSeedCharacteristicMachine
end
