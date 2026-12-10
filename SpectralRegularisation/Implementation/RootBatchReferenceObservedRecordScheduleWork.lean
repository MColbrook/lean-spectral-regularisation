module

public import SpectralRegularisation.Implementation.RootBatchReferenceDescriptorNumericBoundsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedRPriceWork
public import SpectralRegularisation.Implementation.RootBatchPartitionClockWork
public import SpectralRegularisation.Implementation.RootBatchFrozenTargetOutputWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.PrecisionGroups
  NLARootBatch.OccupiedGroups NLARootBatch.FinalQ NLARootBatch.TriangularPreparation NLARootBatch.ReferencePrecision
  NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector

theorem observed_record_schedule {p:Parameters} {A base:CMatrix p.n} {k r l floor:ℕ} {orig ready sel:MachineState}
    (obs:RoundObservation p A base k orig ready sel) (flag:sel.indices 114016=2)
    (a:MachineState) (side:Bool) (D:SourceData p.n r l) (triangle:ℕ→ℕ→ℂ) (gs:ℕ→SelectedGroup) (fs:ℕ→ℕ→ℕ) :
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel levels
    let lim:=max (a.indices 132797) (26*(322*p.n*p.L)+p.n)
    FrozenTargetGroups a p.n (groupCount lev) side gs fs →
    (∀ g:Fin (groupCount lev),(gs g.val).size=groupSize lev g ∧ (gs g.val).height=height lev g) →
    (∀ g:Fin (groupCount lev),OriginalReadableThin side D levels (a.indices 133001+21*g.val) (runStart lev g) (groupSize lev g) (2^groupLevel lev g) floor (a.indices 132797) a.memory ∧
      cachedR lev triangle g floor (a.indices 132797) (a.indices 133001) a.memory) →
    ∀ g:Fin (groupCount lev),(gs g.val).rank≤(gs g.val).size ∧ (gs g.val).levelBits=2^groupLevel lev g ∧
      ∀ x∈groupNaturalFields,fs g.val x.1≤lim :=by
  intro levels lev lim book shape records g
  obtain ⟨thin,cols,bias,rdesc⟩:=records g
  obtain ⟨rank,bits,bounds⟩:=descriptor_natural_bounds thin rdesc (book.natural g.val g.isLt)
  let scene:=storedScene (groupAt a g.val) (fs g.val)
  have count:(fs g.val) 0=(gs g.val).rank:=((stored_scene_natural a g.val (fs g.val) (0,132700) (by decide)).symm).trans (book.data g.val g.isLt).pending.parameters.count
  have bitword:(fs g.val) 2=26*(gs g.val).levelBits:=((stored_scene_natural a g.val (fs g.val) (2,132702) (by decide)).symm).trans (book.data g.val g.isLt).pending.parameters.bits
  have nonempty:=group_size_positive lev g
  let idx:=column lev g ⟨0,nonempty⟩
  have under:2^lev idx≤∑ i:Fin p.n,2^lev i:=by
    exact Finset.single_le_sum (fun (i:Fin p.n) _=>Nat.zero_le ((2:ℕ)^lev i)) (Finset.mem_univ idx)
  have mass:(∑ i:Fin p.n,2^lev i)≤322*p.n*p.L:=by
    rw [show (∑ i:Fin p.n,2^lev i)=∑ i:Fin p.n,recordBits p.L (weight ready i) from sorted_bit_mass levels]
    exact (observed_batch_precision obs flag).1
  have bitCap:2^groupLevel lev g≤322*p.n*p.L:=by
    rw [show groupLevel lev g=lev idx from (column_level lev (ordered_level_antitone levels) g ⟨0,nonempty⟩).symm]
    exact under.trans mass
  have hgt:=height_le_dimension lev g
  have split:=height_run_start_size lev g
  refine ⟨?_,by omega,?_⟩
  · rw [←count,(shape g).1];exact rank
  · intro x hx;have prior:=bounds x hx;dsimp [lim];omega
end NLARootBatch.ReferenceTransport
end
