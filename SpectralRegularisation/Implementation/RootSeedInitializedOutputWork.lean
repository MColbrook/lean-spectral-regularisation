module

public import SpectralRegularisation.Implementation.RootSeedInitializedPreparationWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedInitializedMachine
open DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator

def inputMatrix (s : MachineState) : CMatrix (s.indices 0) :=
  NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) s.memory

def reducedH (s : MachineState) (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))) :
    CMatrix (s.indices 0) :=
  NLARootSeedClipping.clippedH
    (NLARootSeedHessenbergPair.traceLeft pairs*inputMatrix s*
      NLARootSeedHessenbergPair.traceRight pairs) (s.registers 89/128)

def finalState (s r : MachineState) : MachineState :=
  NLARootSeedStages.shiftedFinal sources {restoredState s {r with pc:=0} with pc:=0}

structure Output (s f : MachineState)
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
  pair_count : pairs.length < s.indices 0*s.indices 0
  hmatrix : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) f.memory=
    reducedH s pairs
  umatrix : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) f.memory=
    NLARootSeedHessenbergPair.traceLeft pairs
  vmatrix : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) f.memory=
    NLARootSeedHessenbergPair.traceRight pairs
  basis : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 19) f.memory=
    NLARootSeedKrylov.krylovMatrix (reducedH s pairs)
  vector : ∀row : Fin (s.indices 0), NLAPolynomialDegree.readComplex f.memory (s.indices 21) row.val=
    NLARootSeedKrylov.krylovVector (reducedH s pairs) (s.indices 0) row
  hessenberg : NLARootSeedKrylov.upperHessenberg
    (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) f.memory)
  basis_isUnit : 0 < s.registers 89 →
    IsUnit (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 19) f.memory)
  left_inverse : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) f.memory*
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) f.memory=1
  right_inverse : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) f.memory*
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) f.memory=1
  left_norm : ‖NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) f.memory‖ ≤ 1
  right_norm : ‖NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) f.memory‖ ≤ (100:ℝ)/99
  input_preserved : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) f.memory=inputMatrix s
  eta : f.registers 88=s.registers 89/128
  outside : ∀addr,
    (addr < s.indices 16 ∨ s.indices 16+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < s.indices 17 ∨ s.indices 17+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < s.indices 18 ∨ s.indices 18+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < s.indices 19 ∨ s.indices 19+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < s.indices 20 ∨ s.indices 20+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < s.indices 21 ∨ s.indices 21+2*s.indices 0 ≤ addr) →
    (addr < s.indices 22 ∨ s.indices 22+2*s.indices 0 ≤ addr) →
    f.memory addr=s.memory addr
  indices : ∀i, 61100 ≤ i → f.indices i=s.indices i
  reals : ∀q, 89 ≤ q → f.registers q=s.registers q

end NLARootSeedInitializedMachine
end
