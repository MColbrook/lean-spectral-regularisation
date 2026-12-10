module

public import SpectralRegularisation.Implementation.RootAssemblyMomentIndexSetFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentBothIntegerGramsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentObservedGramSourceFrameWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorInputsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 40000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAResolventTrueVectors NLARootBatch.ReferenceTransport
theorem integer_gram_source_frame {s f:MachineState} {t:ℕ} (go:execute quantizeBothGrams t s=some f):
    ∀ i∈gramOriginalSourcePorts,f.indices i=s.indices i:=by
  have valid:avoidsIndexSet quantizeBothGrams gramOriginalSourcePorts.contains:=by unfold avoidsIndexSet;decide +kernel
  intro i hi;exact index_set_frame _ _ valid go (by simpa using hi)

theorem view_after_integer_grams {n r l F G t:ℕ} {D:SourceData n r l} {levels:Fin n→ℕ} {a f:MachineState}
    (go:execute quantizeBothGrams t a=some f) (grow:a.indices 31≤f.indices 31)
    (old:∀ x,x<a.indices 31 → f.memory x=a.memory x) (view:SourceView n levels D.X₀ D.W₀ D.eigenvals F a)
    (input:NumeratorInputs D G a) (fresh:G≤a.indices 31):SourceView n levels D.X₀ D.W₀ D.eigenvals F f ∧ NumeratorInputs D G f:=by
  have keep:=integer_gram_source_frame go
  constructor
  · apply view.transport (view.live.trans grow) (fun x hx=>old x (hx.trans_le view.live))
    intro i hi;apply keep;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;>decide
  · apply input.transport (fun x hx=>old x (hx.trans_le fresh))
    intro i hi;apply keep;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;>decide
end NLARootBatch.MomentConstruction
end
