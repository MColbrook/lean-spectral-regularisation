module

public import SpectralRegularisation.Implementation.RootSeedBasisVectorWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedBasisMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootSeedStages

def finalState (inverseProgram : Program) (s r : MachineState) : MachineState :=
  shiftedFinal (sources inverseProgram) {restoredState s {r with pc:=0} with pc:=0}

structure ChainData (q R : ℕ) (s i j l r : MachineState)
    (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))) : Prop where
  initialized : NLARootSeedInitializedMachine.Output {run captureAssignments s with pc:=0} i pairs
  conjugated : NLARootSeedConjugationMachine.Output
    {conjugationState s {i with pc:=0} with pc:=0} j
  vector : vectorWords (s.indices 0) (s.indices 22) l.memory=
    (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) i.memory).mulVec
      (NLARootSeedKrylov.krylovVector
        (NLARootSeedInitializedMachine.reducedH {run captureAssignments s with pc:=0} pairs)
        (s.indices 0))
  vector_frame : NLARootSeedKrylovMachine.SpanFrame j l (s.indices 22) (s.indices 0)
  inverse_left : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 24) r.memory*
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 20) r.memory=1
  inverse_right : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 20) r.memory*
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 24) r.memory=1
  lower : ∀addr, addr < s.indices 24 → r.memory addr=l.memory addr
  outside_inverse : ∀addr,
    (addr < s.indices 24 ∨ s.indices 24+2*(s.indices 0*s.indices 0) ≤ addr) →
    (addr < NLAUniformGramInverseRootSetup.freshBase (s.indices 0) (s.indices 20) (s.indices 24) ∨
      NLAUniformGramInverseRoot.workspaceEnd q R (s.indices 0) (s.indices 20) (s.indices 24) ≤ addr) →
    r.memory addr=l.memory addr
  eta : r.registers 88=s.registers 89/128
  cache : Cache s r
  indices : ∀k, 63100 ≤ k → r.indices k=s.indices k
  reals : ∀k, 89 ≤ k → r.registers k=s.registers k

theorem conjugation_high (s i : MachineState) (k : ℕ) (hk : 63100 ≤ k) :
    (conjugationState s i).indices k=i.indices k :=by
  simp [conjugationState,Function.update_apply,show k ≠ 0 by omega,
    show k ≠ 15 by omega,show k ≠ 16 by omega,show k ≠ 17 by omega,
    show k ≠ 18 by omega,show k ≠ 19 by omega,show k ≠ 20 by omega]

theorem conjugation_entry_layout (s i : MachineState) (hL : Layout s) :
    NLARootSeedConjugationMachine.Layout {conjugationState s {i with pc:=0} with pc:=0} :=by
  have h:=conjugation_layout s {i with pc:=0} hL
  exact ⟨h.hu,h.uv,h.vk,h.kw,h.wb⟩

theorem vector_below (n base cutoff : ℕ) (s f : MachineState)
    (hbase : base+2*n ≤ cutoff)
    (hf : ∀addr, addr < cutoff → f.memory addr=s.memory addr) :
    vectorWords n base f.memory=vectorWords n base s.memory :=by
  funext row
  have h0 : base+2*row.val < cutoff :=by have hr:=row.isLt;omega
  have h1 : base+2*row.val+1 < cutoff :=by have hr:=row.isLt;omega
  simp only [vectorWords,NLAPolynomialDegree.readComplex,hf _ h0,hf _ h1]

end NLARootSeedBasisMachine
end
