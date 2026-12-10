module

public import SpectralRegularisation.Implementation.RootSeedReductionOuterWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedReductionMachine
open DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator

def transformedH (s : MachineState) (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))) : CMatrix (s.indices 0) :=
  NLARootSeedHessenbergPair.traceLeft pairs*
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) s.memory*
    NLARootSeedHessenbergPair.traceRight pairs

def reducedH (s : MachineState) (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))) : CMatrix (s.indices 0) :=
  NLARootSeedClipping.clippedH (transformedH s pairs) (s.registers 88)

structure Output (s f : MachineState) (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))) : Prop where
  count : f.indices 0=s.indices 0
  hbase : f.indices 15=s.indices 15
  ubase : f.indices 16=s.indices 16
  vbase : f.indices 17=s.indices 17
  bits : f.indices 18=s.indices 18
  kbase : f.indices 19=s.indices 19
  wbase : f.indices 20=s.indices 20
  xbase : f.indices 21=s.indices 21
  ybase : f.indices 22=s.indices 22
  pair_count : pairs.length < s.indices 0*s.indices 0
  hmatrix : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) f.memory=reducedH s pairs
  umatrix : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) f.memory=
    NLARootSeedHessenbergPair.traceLeft pairs*NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) s.memory
  vmatrix : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) f.memory=
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) s.memory*NLARootSeedHessenbergPair.traceRight pairs
  basis : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 19) f.memory=
    NLARootSeedKrylov.krylovMatrix (reducedH s pairs)
  vector : ∀row : Fin (s.indices 0), NLAPolynomialDegree.readComplex f.memory (s.indices 21) row.val=
    NLARootSeedKrylov.krylovVector (reducedH s pairs) (s.indices 0) row
  hessenberg : NLARootSeedKrylov.upperHessenberg
    (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) f.memory)
  basis_isUnit : 0 < s.registers 88 →
    IsUnit (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 19) f.memory)
  quality : ∀e ∈ pairs, e.1*e.2=1 ∧ e.2*e.1=1 ∧ ‖e.1‖ ≤ 1 ∧ ‖e.2‖ ≤ 1+2*(1/2)^(s.indices 18)
  left_inverse : NLARootSeedHessenbergPair.traceLeft pairs*NLARootSeedHessenbergPair.traceRight pairs=1
  right_inverse : NLARootSeedHessenbergPair.traceRight pairs*NLARootSeedHessenbergPair.traceLeft pairs=1
  seed_bounds : 2*(1/2)^(s.indices 18) ≤ NLARootSeedProductBudget.seedEpsilon (s.indices 0) →
    ‖NLARootSeedHessenbergPair.traceLeft pairs‖ ≤ 1 ∧ ‖NLARootSeedHessenbergPair.traceRight pairs‖ ≤ (100:ℝ)/99
  outside : ∀addr,
    (addr < s.indices 15 ∨ s.indices 15+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < s.indices 16 ∨ s.indices 16+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < s.indices 17 ∨ s.indices 17+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < s.indices 19 ∨ s.indices 19+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < s.indices 20 ∨ s.indices 20+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < s.indices 21 ∨ s.indices 21+2*s.indices 0 ≤ addr) →
    (addr < s.indices 22 ∨ s.indices 22+2*s.indices 0 ≤ addr) → f.memory addr=s.memory addr
  indices : ∀i, 60300 ≤ i → f.indices i=s.indices i
  reals : ∀r, 88 ≤ r → f.registers r=s.registers r

end NLARootSeedReductionMachine
end
