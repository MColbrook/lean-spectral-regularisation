module

public import SpectralRegularisation.Implementation.RootBatchReferenceFetchedSelectedGroupWork
public import SpectralRegularisation.Implementation.RootBatchGroupReadBoundsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.TriangularPreparation NLANodewiseQuotient

/-- All inputs prepared before the accumulator satisfy the consumer's read
bounds at that earlier frontier, even if later target scratch grew. -/
theorem LoadedReferenceFields.read_bounds {n r l start rows b d address floor cap matrix poles q B : ℕ}
    {left : Bool} {D : SourceData n r l} {levels : Fin n→ℕ} {U : ℕ→ℕ→ℂ}
    {src image f : MachineState} {rc rb : Bool→ℕ} {tri : Bool→ℕ→ℕ→ℝ}
    (fields : LoadedReferenceFields rows b d q image f rc rb)
    (cf : FactoredNumerator left D levels start rows matrix poles b q U src image)
    (rt : StoredRDescriptor floor cap address n b d rows rc rb tri image.memory)
    (inside : start+rows≤n) (mem : f.memory=image.memory)
    (topI : image.indices 31≤B) (topR : cap≤B)
    (width : f.indices 143000=numeratorWidth left r l)
    (z : ℂ) (node : complexWord f.memory (f.indices 132750)=z) (nodeLive : f.indices 132750+2≤B)
    (compact : compactRowBase f left+2*f.indices 143000≤B) :
    GroupReadBounds (genuineSelectedGroup b rows q d U tri z (groupPole left D levels start)) f left B := by
  let a : MachineState:={f with indices:=Function.update f.indices 31 B}
  have front : a.indices 31=B:=by simp [a]
  have outside (k : ℕ) (hk : k≠31) : a.indices k=f.indices k:=by simp [a,hk]
  have fs : LoadedReferenceFields rows b d q image a rc rb:=by
    refine ⟨?_,fields.mesh,fields.shift,fields.radix,fields.thinPlace,fields.scale,fields.rPlace⟩
    intro x hx
    have good : ∀ y∈groupNaturalFields,y.2≠31:=by simp [groupNaturalFields]
    rw [outside _ (good x hx)];exact fields.natData x hx
  have w : a.indices 143000=numeratorWidth left r l:=(outside _ (by decide)).trans width
  have no : complexWord a.memory (a.indices 132750)=z:=by rw [outside _ (by decide)];exact node
  have nd : a.indices 132750+2≤a.indices 31:=by rw [front,outside _ (by decide)];exact nodeLive
  obtain ⟨up,rp⟩:=fs.packed_sources cf rt (show a.memory=image.memory from mem) (front ▸ topI) (front ▸ topR)
  obtain ⟨raw,thin,_⟩:=fs.original_rows cf inside (show a.memory=image.memory from mem) (front ▸ topI) w z no nd
  refine ⟨?_,?_,?_,?_,nodeLive,?_,?_,?_,compact⟩
  · intro p;have h:=up.cs p;rw [front,outside _ (by cases p <;> decide)] at h;exact h
  · intro p;have h:=up.bs p;rw [front,outside _ (by cases p <;> decide)] at h;exact h
  · intro p;have h:=rp.cs p;rw [front,outside _ (by cases p <;> decide)] at h;exact h
  · intro p;have h:=rp.bs p;rw [front,outside _ (by cases p <;> decide)] at h;exact h
  · intro j hj;have h:=raw.polesSpan j hj;rw [front,outside _ (by decide)] at h;exact h
  · intro i hi j hj
    have h:=raw.matrixSpan i hi j (by rw [outside _ (by decide)];exact hj)
    rw [front,outside 132754 (by decide),outside 143000 (by decide)] at h;exact h
  · rw [front,outside 132780 (by decide),outside 143000 (by decide)] at thin;exact thin
end NLARootBatch.ReferenceTransport
end
