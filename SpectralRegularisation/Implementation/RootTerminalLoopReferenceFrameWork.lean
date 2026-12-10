module

public import SpectralRegularisation.Implementation.RootTerminalLoopSpectrumWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootTerminalExecution NLARootRecurrentSelector NLARootInstalledArrayViews NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator

structure ReferenceEqual (a b : MachineState) : Prop where
  memory : b.memory=a.memory
  port : ∀ i∈[0,31,118000,120001,120002,120003,120004],b.indices i=a.indices i

theorem equal_reference_transport {p : Parameters} {base trial proxy : CMatrix p.n} {j : ℕ} {a b : MachineState}
    (m : Materialized p trial proxy a) (spans : StoredSpans p.n a.indices) (fit : InstalledNorms p a)
    (ledger : TerminalLedger p base j ⟨physicalB p.n a,physicalE p.n a⟩) (eq : ReferenceEqual a b) :
    Materialized p trial proxy b ∧ StoredSpans p.n b.indices ∧ InstalledNorms p b ∧
    TerminalLedger p base j ⟨physicalB p.n b,physicalE p.n b⟩ := by
  have n0:=eq.port 0 (by decide)
  have fr:=eq.port 31 (by decide)
  have ib:=eq.port 120001 (by decide)
  have ix:=eq.port 120002 (by decide)
  have iw:=eq.port 120003 (by decide)
  have il:=eq.port 120004 (by decide)
  have ie:=eq.port 118000 (by decide)
  have bb : physicalB p.n b=physicalB p.n a:=by simp only [physicalB,eq.memory,ib]
  have xx : physicalX p.n b=physicalX p.n a:=by simp only [physicalX,eq.memory,ix]
  have ww : physicalW p.n b=physicalW p.n a:=by simp only [physicalW,eq.memory,iw]
  have ee : physicalE p.n b=physicalE p.n a:=by simp only [physicalE,eq.memory,ie]
  have ll : physicalValues p.n b=physicalValues p.n a:=by simp only [physicalValues,eq.memory,il]
  refine ⟨⟨n0.trans m.dimension,?_,ee.trans m.error,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,
    ⟨?_,?_⟩,?_⟩
  · simpa only [ib,fr] using m.frontier
  · simpa only [ww,xx] using m.left_inverse
  · simpa only [ww,xx] using m.right_inverse
  · simpa only [bb,ww,xx,ll] using m.diagonalization
  · simpa only [ll] using m.injective
  · simpa only [bb] using m.simple
  · simpa only [bb] using m.rank
  · simpa only [bb] using m.small
  · simpa only [bb] using m.retention
  · simpa only [ib,fr] using spans.current
  · simpa only [ix,fr] using spans.right
  · simpa only [iw,fr] using spans.inverse
  · simpa only [il,fr] using spans.nodes
  · simpa only [ie,fr] using spans.proxy
  · simpa only [xx] using fit.columns
  · simpa only [ww] using fit.inverse
  · simpa only [bb,ee] using ledger

theorem penalty_reference_equal {a b : MachineState} (mem : b.memory=a.memory)
    (ix : ∀ i≤140000,i≠91010 → i≠107800 → b.indices i=a.indices i) : ReferenceEqual a b := by
  refine ⟨mem,?_⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  apply ix <;> omega
#print axioms equal_reference_transport
end NLARootTerminalContinuation
end
