module

public import SpectralRegularisation.Implementation.RootBatchReferenceReadableThinGroupsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceThinConsumerPendingWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed

structure ThinFieldImage (address rows b q : ℕ) (s : MachineState) : Prop where
  rank : s.memory address=(q:ℝ)
  column : ∀ part : Bool,s.memory (address+(if part then 4 else 3))=(s.indices (planeColumn part):ℝ)
  bias : ∀ part : Bool,s.memory (address+(if part then 6 else 5))=(s.indices (planeBias part):ℝ)
  poles : s.memory (address+7)=(s.indices 132751:ℝ)
  numerator : s.memory (address+8)=(s.indices 132754:ℝ)
  factor : s.memory (address+9)=(s.indices 132780:ℝ)
  place : s.memory (address+18)=((2^(26*b):ℕ):ℝ)^rows
  scale : s.memory (address+19)=groupScale b

theorem ReadableThin.field_image {n r l address start rows b floor front : ℕ} {left : Bool} {D : SourceData n r l}
    {levels : Fin n→ℕ} {mem : ℕ→ℝ}
    (h:ReadableThin left D levels address start rows b floor front mem) :
    ∃ (matrix poles q : ℕ) (U : ℕ→ℕ→ℂ) (src image : MachineState),
      image.memory=mem ∧ image.indices 31≤front ∧ src.indices 0=rows ∧ src.indices 1=numeratorWidth left r l ∧
      FactoredNumerator left D levels start rows matrix poles b q U src image ∧ ThinFieldImage address rows b q image := by
  obtain ⟨matrix,poles,q,U,src,packed,written,_,_,high,rowsW,wide,_,ports,record,wds,fac⟩:=h
  let image:MachineState:={written with memory:=mem}
  have word (i : ℕ) (hi : isThinOffset i) : image.memory (address+i)=written.memory (address+i):=wds i hi
  have index (k : ℕ) (hk : k∈thinDataPorts) : image.indices k=packed.indices k:=ports k hk
  refine ⟨matrix,poles,q,U,src,image,rfl,high,rowsW,wide,fac,?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,(word 18 (by unfold isThinOffset;omega)).trans record.place,(word 19 (by unfold isThinOffset;omega)).trans record.scale⟩
  · have w0 : image.memory address=written.memory address:=by simpa only [Nat.add_zero] using word 0 (by unfold isThinOffset;omega)
    exact w0.trans (record.rank.trans (congrArg (fun k:ℕ=>(k:ℝ)) ((index _ (by decide)).symm.trans fac.rank)))
  · intro part;apply (word _ (by cases part <;> unfold isThinOffset <;> decide)).trans
    exact (record.col part).trans (congrArg (fun k:ℕ=>(k:ℝ)) (index _ (by cases part <;> decide)).symm)
  · intro part;apply (word _ (by cases part <;> unfold isThinOffset <;> decide)).trans
    exact (record.bias part).trans (congrArg (fun k:ℕ=>(k:ℝ)) (index _ (by cases part <;> decide)).symm)
  · exact (word _ (by unfold isThinOffset;omega)).trans (record.poles.trans (congrArg (fun k:ℕ=>(k:ℝ)) (index _ (by decide)).symm))
  · exact (word _ (by unfold isThinOffset;omega)).trans (record.raw.trans (congrArg (fun k:ℕ=>(k:ℝ)) (index _ (by decide)).symm))
  · exact (word _ (by unfold isThinOffset;omega)).trans (record.thin.trans (congrArg (fun k:ℕ=>(k:ℝ)) (index _ (by decide)).symm))
end NLARootBatch.ReferenceTransport
end
