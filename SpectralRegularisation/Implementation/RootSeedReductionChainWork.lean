module

public import SpectralRegularisation.Implementation.RootSeedReductionOutputWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedReductionMachine
open DeterministicSpectralRegularisation NLARootSeedStages
open scoped Matrix.Norms.L2Operator

def clipEntryState (s o : MachineState) : MachineState :=
  {beforeClipState s {o with pc:=0} with pc:=0}

def finalState (s k : MachineState) : MachineState :=
  shiftedFinal sources {restoredState s {k with pc:=0} with pc:=0}

/-- Internal conclusion derived from the actual outer call after captured inputs. -/
structure OuterData (s o : MachineState) (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))) : Prop where
  cache : Cache s o
  pair_count : pairs.length < s.indices 0*s.indices 0
  hessenberg : NLARootSeedKrylov.upperHessenberg
    (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) o.memory)
  hmatrix : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) o.memory=transformedH s pairs
  umatrix : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) o.memory=
    NLARootSeedHessenbergPair.traceLeft pairs*NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) s.memory
  vmatrix : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) o.memory=
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) s.memory*NLARootSeedHessenbergPair.traceRight pairs
  quality : ∀e ∈ pairs, e.1*e.2=1 ∧ e.2*e.1=1 ∧ ‖e.1‖ ≤ 1 ∧ ‖e.2‖ ≤ 1+2*(1/2)^(s.indices 18)
  left_inverse : NLARootSeedHessenbergPair.traceLeft pairs*NLARootSeedHessenbergPair.traceRight pairs=1
  right_inverse : NLARootSeedHessenbergPair.traceRight pairs*NLARootSeedHessenbergPair.traceLeft pairs=1
  seed_bounds : 2*(1/2)^(s.indices 18) ≤ NLARootSeedProductBudget.seedEpsilon (s.indices 0) →
    ‖NLARootSeedHessenbergPair.traceLeft pairs‖ ≤ 1 ∧ ‖NLARootSeedHessenbergPair.traceRight pairs‖ ≤ (100:ℝ)/99
  outside : ∀addr,
    (addr < s.indices 15 ∨ s.indices 15+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < s.indices 16 ∨ s.indices 16+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < s.indices 17 ∨ s.indices 17+2*(s.indices 0*s.indices 0) ≤ addr) → o.memory addr=s.memory addr
  indices : ∀i, 60300 ≤ i → o.indices i=s.indices i
  reals : ∀r, 88 ≤ r → o.registers r=s.registers r

end NLARootSeedReductionMachine
end
