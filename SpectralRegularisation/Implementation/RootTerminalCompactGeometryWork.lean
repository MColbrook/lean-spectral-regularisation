module

public import SpectralRegularisation.Implementation.RootTerminalCompactMeaningWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalCompact
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootReferenceContinuation NLAFFTClientCauchyDenseCanonicalData NLARootTerminalContinuation
open scoped Matrix.Norms.L2Operator

theorem copied_entry {n base src j : ℕ} {a b : ℕ→ℝ}
    (h : ∀ t,t<2*n → b (base+t)=a (src+t)) (hj : j<n) :
    NLAPolynomialDegree.readComplex b base j=NLAPolynomialDegree.readComplex a src j := by
  apply Complex.ext
  · exact h _ (by omega)
  · simpa only [NLAPolynomialDegree.readComplex,Nat.add_assoc] using h (2*j+1) (by omega)

theorem copied_square {n base src : ℕ} {a b : ℕ→ℝ}
    (h : ∀ t,t<squareWords n → b (base+t)=a (src+t)) : rawMatrix b base n n=rawMatrix a src n n := by
  ext i j
  have within : i.val*n+j.val<n*n:=by
    calc
      _ < i.val*n+n := Nat.add_lt_add_left j.isLt _
      _ = (i.val+1)*n := by ring
      _ ≤ n*n := Nat.mul_le_mul_right _ i.isLt
  apply copied_entry (n:=n*n) _ within
  simpa only [squareWords,Nat.mul_assoc] using h

structure Layout (n : ℕ) (s : MachineState) : Prop where
  dimension : s.indices 0=n
  proxy : s.indices 118000=0
  right : s.indices 120002=squareWords n
  inverse : s.indices 120003=2*squareWords n
  nodes : s.indices 120004=3*squareWords n
  current : s.indices 120001=3*squareWords n+vectorWords n
  front : s.indices 31=compactEnd n

theorem compact_views {n : ℕ} {s f : MachineState} (layout : Layout n f) (words : CopiedArrays n s.indices s.memory f.memory) :
    physicalB n f=physicalB n s ∧ physicalE n f=physicalE n s ∧ physicalX n f=physicalX n s ∧
    physicalW n f=physicalW n s ∧ physicalValues n f=physicalValues n s := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold physicalB;rw [layout.current];exact copied_square words.current
  · unfold physicalE;rw [layout.proxy];apply copied_square;simpa only [zero_add] using words.proxy
  · unfold physicalX;rw [layout.right];exact copied_square words.right
  · unfold physicalW;rw [layout.inverse];exact copied_square words.inverse
  · funext i
    change NLAPolynomialDegree.readComplex f.memory (f.indices 120004) i.val=_
    rw [layout.nodes]
    exact copied_entry words.nodes i.isLt

theorem compact_transport {p : Parameters} {base B E : CMatrix p.n} {j : ℕ} {s f : MachineState}
    (m : Materialized p B E s) (fit : InstalledNorms p s)
    (ledger : TerminalLedger p base j ⟨physicalB p.n s,physicalE p.n s⟩)
    (layout : Layout p.n f) (words : CopiedArrays p.n s.indices s.memory f.memory) :
    Materialized p B E f ∧ StoredSpans p.n f.indices ∧ InstalledNorms p f ∧
    TerminalLedger p base j ⟨physicalB p.n f,physicalE p.n f⟩ := by
  obtain ⟨bb,ee,xx,ww,vv⟩:=compact_views layout words
  refine ⟨⟨layout.dimension,?_,ee.trans m.error,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rw [layout.current,layout.front];change 3*squareWords p.n+vectorWords p.n+squareWords p.n=4*squareWords p.n+vectorWords p.n;omega
  · simpa only [xx,ww] using m.left_inverse
  · simpa only [xx,ww] using m.right_inverse
  · simpa only [bb,xx,ww,vv] using m.diagonalization
  · simpa only [vv] using m.injective
  · simpa only [bb] using m.simple
  · simpa only [bb] using m.rank
  · simpa only [bb] using m.small
  · simpa only [bb] using m.retention
  · rw [layout.current,layout.front];change 3*squareWords p.n+vectorWords p.n+squareWords p.n≤4*squareWords p.n+vectorWords p.n;omega
  · rw [layout.right,layout.front];change squareWords p.n+squareWords p.n≤4*squareWords p.n+vectorWords p.n;omega
  · rw [layout.inverse,layout.front];change 2*squareWords p.n+squareWords p.n≤4*squareWords p.n+vectorWords p.n;omega
  · rw [layout.nodes,layout.front];change 3*squareWords p.n+vectorWords p.n≤4*squareWords p.n+vectorWords p.n;omega
  · rw [layout.proxy,layout.front];change 0+squareWords p.n≤4*squareWords p.n+vectorWords p.n;omega
  · simpa only [xx] using fit.columns
  · simpa only [ww] using fit.inverse
  · simpa only [bb,ee] using ledger
#print axioms compact_views
#print axioms compact_transport
end NLARootTerminalCompact
end

