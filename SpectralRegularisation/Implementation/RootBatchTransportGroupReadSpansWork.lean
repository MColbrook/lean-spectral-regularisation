module

public import SpectralRegularisation.Implementation.RootBatchGroupViewFromPrefixWork
public import SpectralRegularisation.Implementation.RootBatchGroupReadTransportWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation
theorem GroupWordFrame.read_bounds {G : SelectedGroup} {a f : MachineState} {B : ℕ} {left : Bool}
    (h : GroupWordFrame a f B) (old : GroupReadBounds G a left B) : GroupReadBounds G f left B :=by
  have uc (z : Bool) : f.indices (columnPort z)=a.indices (columnPort z):=by
    cases z <;> first | exact h.directory (3,132707) (by decide +kernel) | exact h.directory (4,132708) (by decide +kernel)
  have ub (z : Bool) : f.indices (biasPort z)=a.indices (biasPort z):=by
    cases z <;> first | exact h.directory (5,132709) (by decide +kernel) | exact h.directory (6,132710) (by decide +kernel)
  have rc (z : Bool) : f.indices (nextColumn z)=a.indices (nextColumn z):=by
    cases z <;> first | exact h.directory (11,132811) (by decide +kernel) | exact h.directory (12,132812) (by decide +kernel)
  have rb (z : Bool) : f.indices (nextBias z)=a.indices (nextBias z):=by
    cases z <;> first | exact h.directory (13,132813) (by decide +kernel) | exact h.directory (14,132814) (by decide +kernel)
  have poles:=h.directory (7,132751) (by decide +kernel)
  have raw:=h.directory (8,132754) (by decide +kernel)
  have thin:=h.directory (9,132780) (by decide +kernel)
  refine ⟨fun p=>uc p ▸ old.uCols p,fun p=>ub p ▸ old.uBias p,fun p=>rc p ▸ old.rCols p,fun p=>rb p ▸ old.rBias p,
    h.target ▸ old.target,fun j hj=>poles ▸ old.poles j hj,?_,?_,?_⟩
  · intro i hi j hj;rw [raw,h.width];exact old.raw i hi j (h.width ▸ hj)
  · rw [thin,h.width];exact old.thin
  · rw [h.compact,h.width];exact old.cofactor

theorem GroupReadBounds.enlarge {G : SelectedGroup} {a : MachineState} {B C : ℕ} {left : Bool}
    (h : GroupReadBounds G a left B) (le : B≤C) : GroupReadBounds G a left C:=
  ⟨fun p=>(h.uCols p).trans le,fun p=>(h.uBias p).trans le,fun p=>(h.rCols p).trans le,fun p=>(h.rBias p).trans le,
    h.target.trans le,fun j hj=>(h.poles j hj).trans le,fun i hi j hj=>(h.raw i hi j hj).trans le,h.thin.trans le,h.cofactor.trans le⟩
end NLARootBatch.Packed
end
