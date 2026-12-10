module

public import SpectralRegularisation.Implementation.RootBatchReferenceThinFactorAfterAppendWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed

/-- Only the words of the group's allocated interval need survive later
preprocessing. Earlier descriptor writes and later allocations are allowed. -/
theorem FactoredNumerator.from_surviving_interval {n r l start rows matrix poles b q : ℕ} {left : Bool}
    {D : SourceData n r l} {levels : Fin n→ℕ} {U : ℕ→ℕ→ℂ} {src f : MachineState}
    (h : FactoredNumerator left D levels start rows matrix poles b q U src f)
    (width : src.indices 1=numeratorWidth left r l) (loc : ThinLocations matrix f) (pole : matrix≤poles)
    (new : ℕ→ℝ) (same : ∀ x,matrix≤x → x<f.indices 31 → new x=f.memory x) :
    FactoredNumerator left D levels start rows matrix poles b q U src {f with memory:=new} := by
  let middle:=fun x=>if x<f.indices 31 then new x else f.memory x
  have stable (x : ℕ) (hx : matrix≤x) : middle x=f.memory x := by
    by_cases low : x<f.indices 31
    · simpa only [middle,if_pos low] using same x hx low
    · simp only [middle,if_neg low]
  have earlier:=h.after_lower_writes middle loc le_rfl pole stable
  exact earlier.after_append width new (fun x hx=>by change new x=middle x;simp only [middle,if_pos hx])
end NLARootBatch.ReferenceTransport
end
