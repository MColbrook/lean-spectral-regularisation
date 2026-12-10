module

public import SpectralRegularisation.Implementation.RootBatchReferenceAssembleFrozenTargetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.ReferencePrecision
  NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLARootIndividualReference NLARootLocalStagePotential
  NLAIndividualReferenceSelector NLARootBatch.TriangularPreparation NLANodewiseQuotient
theorem observed_frozen_target {p : Parameters} {A base : CMatrix p.n} {k r l floor : ℕ} {first ready selected : MachineState}
    (obs : RoundObservation p A base k first ready selected) (flag:selected.indices 114016=2)
    (D:SourceData p.n r l) (values:D.eigenvals=physicalValues p.n first)
    (left:Bool) (R:CMatrix p.n) (triangle:ℕ→ℕ→ℂ) (readR:∀ i j:Fin p.n,triangle i.val j.val=R i j)
    (a:MachineState) (z:ℂ) (y:Fin p.n→ℂ)
    (width:a.indices 143000=numeratorWidth left r l) (node:complexWord a.memory (a.indices 132750)=z)
    (nodeLive:a.indices 132750+2≤a.indices 132797) (compact:compactRowBase a left+2*a.indices 143000≤a.indices 132797)
    (upper : ∀ i j:Fin p.n,j.val < i.val → R i j=0)
    (sum:a.indices 132797+2*p.n≤a.indices 133011) (rad:‖z‖≤2) (nz:∀ idx:Fin p.n,z≠sourcePole left D idx) :
    let lv:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel lv
    (∀ i:Fin p.n,(∑ t∈Finset.range (numeratorWidth left r l),scaledNumeratorEntry left D (sortedPermutation lv i) t*compactValue a left t)/
      (z-sourcePole left D (sortedPermutation lv i))=y i) →
    (∀ i:Fin p.n,‖y i‖≤2*groupScale (2^lev i)) →
    a.indices 133001+21*groupCount lev≤a.indices 132797 →
    (∀ g:Fin (groupCount lev),OriginalReadableThin left D lv (a.indices 133001+21*g.val) (runStart lev g) (groupSize lev g) (2^groupLevel lev g) floor (a.indices 132797) a.memory ∧
      cachedR lev triangle g floor (a.indices 132797) (a.indices 133001) a.memory) →
    ∃ (gs:ℕ→SelectedGroup) (fields:ℕ→ℕ→ℕ),
      FrozenTargetGroups a p.n (groupCount lev) left gs fields ∧ Nonempty (GroupPartition a left p.n (groupCount lev) gs fields R y) ∧
      ∀ g:Fin (groupCount lev),(gs g.val).size=groupSize lev g ∧ (gs g.val).height=height lev g :=by
  intro lv lev act bound dir records
  apply assemble_target_runs lev (ordered_level_antitone lv) a left R y upper sum dir
  intro g
  exact observed_target_run obs flag D values left R triangle readR a z y width node nodeLive compact sum rad nz act bound g (records g).1 (records g).2

end NLARootBatch.ReferenceTransport
end
