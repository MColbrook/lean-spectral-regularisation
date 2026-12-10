module

public import SpectralRegularisation.Implementation.RootSeedCharacteristicLayoutWork
public import SpectralRegularisation.Implementation.RootSeedCharacteristicTransportWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCharacteristicMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

def finalState (inverseProgram : Program) (s m : MachineState) : MachineState :=
  shiftedFinal (sources inverseProgram) {restoredState s {m with pc:=0} with pc:=0}

structure ChainData (q R : ℕ) (s b v m : MachineState)
    (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))) : Prop where
  seed : NLARootSeedBasisMachine.Output q R {run captureAssignments s with pc:=0} b pairs
  coefficient_words : NLARootSeedBasisMachine.vectorWords (s.indices 0) (coefficientBase s) v.memory=
    (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 24) b.memory).mulVec
      (NLARootSeedBasisMachine.vectorWords (s.indices 0) (s.indices 22) b.memory)
  vector_frame : NLARootSeedKrylovMachine.SpanFrame b v (coefficientBase s) (s.indices 0)
  monic_words : ∀j, j ≤ s.indices 0 →
    NLAPolynomialDegree.readComplex m.memory (tableBase s) j=
      if j < s.indices 0 then -NLAPolynomialDegree.readComplex v.memory (coefficientBase s) j else 1
  monic_frame : NLARootSeedKrylovMachine.SpanFrame v m (tableBase s) (s.indices 0+1)
  cache : Cache s m
  post_indices : ∀k, 63100 ≤ k → m.indices k=b.indices k
  post_reals : ∀k, 88 ≤ k → m.registers k=b.registers k

theorem post_memory {q R : ℕ} {s b v m : MachineState}
    {pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))}
    (hL : NLARootSeedBasisMachine.Layout s) (hD : ChainData q R s b v m pairs) :
    ∀addr,
      (addr < NLAUniformGramInverseRootSetup.freshBase (s.indices 0) (s.indices 20) (s.indices 24) ∨
        NLAUniformGramInverseRoot.workspaceEnd q R (s.indices 0) (s.indices 20) (s.indices 24) ≤ addr) →
      m.memory addr=b.memory addr :=by
  intro addr hScratch
  obtain ⟨hE,hP⟩:=scratch_outside q R s hL addr hScratch
  exact (hD.monic_frame addr hP).trans (hD.vector_frame addr hE)

end NLARootSeedCharacteristicMachine
end
