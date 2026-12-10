module

public import SpectralRegularisation.Implementation.RootBatchReferenceThinRetainedAfterStoreWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed

theorem FactoredNumerator.after_append {n r l start cnt matrix poles b q : ℕ} {left : Bool}
    {D : SourceData n r l} {levels : Fin n→ℕ} {U : ℕ→ℕ→ℂ} {src f : MachineState}
    (h : FactoredNumerator left D levels start cnt matrix poles b q U src f) (srcWidth : src.indices 1=numeratorWidth left r l)
    (mem : ℕ→ℝ) (prior : ∀ x,x<f.indices 31 → mem x=f.memory x) :
    FactoredNumerator left D levels start cnt matrix poles b q U src {f with memory:=mem} := by
  let w:=numeratorWidth left r l
  have eq (ptr j : ℕ) (room : ptr+2*j+2≤f.indices 31) :
      NLAPolynomialDegree.readComplex mem ptr j=NLAPolynomialDegree.readComplex f.memory ptr j :=
    pair_preserved _ _ _ _ (prior _ (by omega)) (prior _ (by omega))
  have bound {m h u : ℕ} (small : m<h) (v : ℕ) (hv : v<u) : m*u+v+1≤h*u := by
    have cap:=Nat.mul_le_mul_right u small
    rw [Nat.succ_mul] at cap;omega
  have H (k j : ℕ) (hk : k<q) (hj : j<w) :
      NLAPolynomialDegree.readComplex mem (f.indices 132780) (k*w+j)=NLAPolynomialDegree.readComplex f.memory (f.indices 132780) (k*w+j) := by
    apply eq;have rank:q≤w:=h.small.trans (min_le_right ..)
    have cap:=bound (hk.trans_le rank) j hj
    have room:=h.thin_span;change f.indices 132780+2*w*w≤f.indices 31 at room
    rw [Nat.mul_assoc] at room;omega
  refine ⟨h.raw.transport h.exceptional_span h.pole_span prior,h.size,h.rank,h.width,h.source_ptr,h.pole_ptr,h.small,
    h.left_span,h.thin_span,h.exceptional_span,h.pole_span,?_,?_,?_,h.tables_live,?_⟩
  · intro i hi k hk;change NLAPolynomialDegree.readComplex mem (f.indices 132854) (i*q+k)=_ ∧ _
    have room:=h.left_span;have cap:=bound hi k hk
    rw [eq _ _ (by omega)];exact h.basis i hi k hk
  · intro i hi j hj;change NLAPolynomialDegree.readComplex mem matrix (i*w+j)=∑ k∈Finset.range q,U i k*NLAPolynomialDegree.readComplex mem (f.indices 132780) (k*w+j)
    have room:=h.exceptional_span;change matrix+2*(cnt*w)≤f.indices 31 at room
    have cap:=bound hi j (show j<w from hj)
    rw [eq _ _ (by omega)]
    apply (h.factors i hi j hj).trans
    apply Finset.sum_congr rfl;intro k hk;rw [H k j (Finset.mem_range.mp hk) hj]
  · intro p;exact (h.planes p).transport _ (h.tables_live p).1 (h.tables_live p).2 prior
  · intro N b' n1 d c z ps coord num distance mag k
    have old:=h.conditioned N b' n1 d c z ps coord num distance mag k
    have equal : (∑ j : Fin (src.indices 1),NLAPolynomialDegree.readComplex mem (f.indices 132780) (k.val*src.indices 1+j.val)*c j)=
        ∑ j : Fin (src.indices 1),NLAPolynomialDegree.readComplex f.memory (f.indices 132780) (k.val*src.indices 1+j.val)*c j := by
      apply Finset.sum_congr rfl;intro j _
      have room : j.val<w:=lt_of_lt_of_eq j.isLt srcWidth
      have width : src.indices 1=w:=srcWidth
      have addr:=congrArg (fun o:ℕ=>k.val*o+j.val) width
      change k.val*src.indices 1+j.val=k.val*w+j.val at addr
      rw [addr,H k.val j.val k.isLt room]
    change ‖∑ j : Fin (src.indices 1),NLAPolynomialDegree.readComplex mem (f.indices 132780) (k.val*src.indices 1+j.val)*c j‖≤_
    rw [equal];exact old
end NLARootBatch.ReferenceTransport
end
