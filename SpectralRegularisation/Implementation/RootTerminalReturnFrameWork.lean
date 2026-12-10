module


public import SpectralRegularisation.Implementation.RootTerminalLiveReferenceWork
public import SpectralRegularisation.Implementation.RootGuardSelectorParametersWork
public import SpectralRegularisation.Implementation.RootRecurrentIntrinsicScoreWork

@[expose] public section

/-! Guarding the selector's cutoff, radius and mode preserves both physical
output matrices, the paired basis, eigenvalues, all five spans and the
actual gain. The low-index frame follows the checked installation proof. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootReferenceContinuation
  NLARootIndividualReference NLAExternalUniformMatrixBackend
open scoped Matrix.Norms.L2Operator

structure TerminalReturn (p : Parameters) (A B E : CMatrix p.n) (s : MachineState) : Prop where
  materialized : Materialized p (B+E) E s
  spans : StoredSpans p.n s.indices
  perturbation : ‖physicalB p.n s-A‖<p.delta/2
  norm : ‖physicalB p.n s‖<2
  gain : potential p ⟨B,0⟩+1≤potential p ⟨physicalB p.n s,physicalE p.n s⟩

theorem terminal_return_frame {p : Parameters} {A B E : CMatrix p.n} {s f : MachineState}
    (h : TerminalReturn p A B E s) (mem : f.memory=s.memory)
    (ix : ∀ i≤140000,i≠114004 → i≠107800 → f.indices i=s.indices i) : TerminalReturn p A B E f := by
  obtain ⟨m,spans,close,norm,gain⟩:=h
  have n0:=ix 0 (by decide) (by decide) (by decide)
  have fr:=ix 31 (by decide) (by decide) (by decide)
  have b:=ix 120001 (by decide) (by decide) (by decide)
  have x:=ix 120002 (by decide) (by decide) (by decide)
  have w:=ix 120003 (by decide) (by decide) (by decide)
  have l:=ix 120004 (by decide) (by decide) (by decide)
  have e:=ix 118000 (by decide) (by decide) (by decide)
  have be : physicalB p.n f=physicalB p.n s:=by simp only [physicalB,mem,b]
  have xe : physicalX p.n f=physicalX p.n s:=by simp only [physicalX,mem,x]
  have we : physicalW p.n f=physicalW p.n s:=by simp only [physicalW,mem,w]
  have ee : physicalE p.n f=physicalE p.n s:=by simp only [physicalE,mem,e]
  have le : physicalValues p.n f=physicalValues p.n s:=by simp only [physicalValues,mem,l]
  refine ⟨⟨n0.trans m.dimension,?_,ee.trans m.error,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    ⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · simpa only [b,fr] using m.frontier
  · simpa only [we,xe] using m.left_inverse
  · simpa only [we,xe] using m.right_inverse
  · simpa only [be,we,xe,le] using m.diagonalization
  · simpa only [le] using m.injective
  · simpa only [be] using m.simple
  · simpa only [be] using m.rank
  · simpa only [be] using m.small
  · simpa only [be] using m.retention
  · simpa only [b,fr] using spans.current
  · simpa only [x,fr] using spans.right
  · simpa only [w,fr] using spans.inverse
  · simpa only [l,fr] using spans.nodes
  · simpa only [e,fr] using spans.proxy
  · simpa only [be] using close
  · simpa only [be] using norm
  · simpa only [be,ee] using gain

end NLARootTerminalContinuation
end
