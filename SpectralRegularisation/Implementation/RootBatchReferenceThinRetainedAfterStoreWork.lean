module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedFactoredNumeratorWork
public import SpectralRegularisation.Implementation.RootBatchReferenceThinAllLocationsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed

/-- A fresh numerator panel and its two encoded planes remain valid when a
lower descriptor slot is filled. Applies to every packed word and every
ordinary H entry used in the conditional coefficient estimate. -/
theorem FactoredNumerator.after_lower_writes {n r l start count matrix poles bits q lo : ℕ}
    {left : Bool} {D : SourceData n r l} {levels : Fin n→ℕ} {U : ℕ→ℕ→ℂ}
    {source a : MachineState} (h : FactoredNumerator left D levels start count matrix poles bits q U source a)
    (mem : ℕ→ℝ) (fresh : ThinLocations lo a) (mat : lo≤matrix) (pol : lo≤poles)
    (frame : ∀ x,lo≤x → mem x=a.memory x) :
    FactoredNumerator left D levels start count matrix poles bits q U source {a with memory:=mem} := by
  have same (b j : ℕ) (hb : lo≤b) : NLAPolynomialDegree.readComplex mem b j=NLAPolynomialDegree.readComplex a.memory b j:=
    pair_preserved _ _ _ _ (frame _ (by omega)) (frame _ (by omega))
  have raw : NumeratorRows left D levels start count matrix poles mem := by
    constructor
    · intro u hu i eq j hj;rw [same _ _ mat];exact h.raw.words u hu i eq j hj
    · intro u hu i eq;rw [same _ _ pol];exact h.raw.nodes u hu i eq
  refine ⟨raw,h.size,h.rank,h.width,h.source_ptr,h.pole_ptr,h.small,h.left_span,h.thin_span,h.exceptional_span,h.pole_span,?_,?_,?_,h.tables_live,?_⟩
  · intro i hi k hk;change NLAPolynomialDegree.readComplex mem (a.indices 132854) _=_ ∧ _
    rw [same _ _ fresh.u];exact h.basis i hi k hk
  · intro i hi j hj
    change NLAPolynomialDegree.readComplex mem matrix _=∑ k∈Finset.range q,U i k*NLAPolynomialDegree.readComplex mem (a.indices 132780) _
    rw [same _ _ mat,h.factors i hi j hj]
    apply Finset.sum_congr rfl;intro k _
    rw [same _ _ fresh.h]
  · intro p
    have cert:=h.planes p
    exact ⟨fun j hj=>(frame _ ((fresh.col p).trans (Nat.le_add_right ..))).trans (cert.columns j hj),
      fun i hi=>(frame _ ((fresh.bias p).trans (Nat.le_add_right ..))).trans (cert.biases i hi)⟩
  · intro N b hn dim c z p coord num near amp k
    have cert:=h.conditioned N b hn dim c z p coord num near amp k
    change ‖∑ j : Fin (source.indices 1),NLAPolynomialDegree.readComplex mem (a.indices 132780)
      (k.val*source.indices 1+j.val)*c j‖≤_
    simpa only [fun j=>same _ j fresh.h] using cert
end NLARootBatch.ReferenceTransport
end
