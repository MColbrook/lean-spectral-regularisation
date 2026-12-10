module

public import SpectralRegularisation.Implementation.RootSeedBasisChainWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedBasisMachine
open DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator

structure Output (q R : ℕ) (s f : MachineState)
    (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))) : Prop where
  count : f.indices 0=s.indices 0
  abase : f.indices 15=s.indices 15
  hbase : f.indices 16=s.indices 16
  ubase : f.indices 17=s.indices 17
  vbase : f.indices 18=s.indices 18
  kbase : f.indices 19=s.indices 19
  wbase : f.indices 20=s.indices 20
  xbase : f.indices 21=s.indices 21
  ybase : f.indices 22=s.indices 22
  bbase : f.indices 23=s.indices 23
  cbase : f.indices 24=s.indices 24
  pair_count : pairs.length < s.indices 0*s.indices 0
  hmatrix : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) f.memory=
    NLARootSeedInitializedMachine.reducedH s pairs
  umatrix : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) f.memory=
    NLARootSeedHessenbergPair.traceLeft pairs
  vmatrix : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) f.memory=
    NLARootSeedHessenbergPair.traceRight pairs
  krylov : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 19) f.memory=
    NLARootSeedKrylov.krylovMatrix (NLARootSeedInitializedMachine.reducedH s pairs)
  basis : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 20) f.memory=
    NLARootSeedHessenbergPair.traceRight pairs*
      NLARootSeedKrylov.krylovMatrix (NLARootSeedInitializedMachine.reducedH s pairs)
  perturbation : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 23) f.memory=
    NLARootSeedHessenbergPair.traceRight pairs*
      NLARootSeedInitializedMachine.reducedH s pairs*NLARootSeedHessenbergPair.traceLeft pairs
  inverse_left : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 24) f.memory*
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 20) f.memory=1
  inverse_right : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 20) f.memory*
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 24) f.memory=1
  last_vector : vectorWords (s.indices 0) (s.indices 22) f.memory=
    (NLARootSeedHessenbergPair.traceRight pairs).mulVec
      (NLARootSeedKrylov.krylovVector
        (NLARootSeedInitializedMachine.reducedH s pairs) (s.indices 0))
  hessenberg : NLARootSeedKrylov.upperHessenberg
    (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) f.memory)
  transform_left_inverse : NLARootSeedHessenbergPair.traceLeft pairs*
    NLARootSeedHessenbergPair.traceRight pairs=1
  transform_right_inverse : NLARootSeedHessenbergPair.traceRight pairs*
    NLARootSeedHessenbergPair.traceLeft pairs=1
  left_norm : ‖NLARootSeedHessenbergPair.traceLeft pairs‖ ≤ 1
  right_norm : ‖NLARootSeedHessenbergPair.traceRight pairs‖ ≤ (100:ℝ)/99
  input_preserved : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) f.memory=
    NLARootSeedInitializedMachine.inputMatrix s
  eta : f.registers 88=s.registers 89/128
  outside : ∀addr,
    (addr < s.indices 16 ∨ s.indices 16+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < s.indices 17 ∨ s.indices 17+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < s.indices 18 ∨ s.indices 18+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < s.indices 19 ∨ s.indices 19+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < s.indices 20 ∨ s.indices 20+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < s.indices 21 ∨ s.indices 21+2*s.indices 0 ≤ addr) →
    (addr < s.indices 22 ∨ s.indices 22+2*s.indices 0 ≤ addr) →
    (addr < s.indices 23 ∨ s.indices 23+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < s.indices 24 ∨ s.indices 24+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < NLAUniformGramInverseRootSetup.freshBase (s.indices 0) (s.indices 20) (s.indices 24) ∨
      NLAUniformGramInverseRoot.workspaceEnd q R (s.indices 0) (s.indices 20) (s.indices 24) ≤ addr) →
    f.memory addr=s.memory addr
  indices : ∀k, 63100 ≤ k → f.indices k=s.indices k
  reals : ∀k, 89 ≤ k → f.registers k=s.registers k

end NLARootSeedBasisMachine
end
