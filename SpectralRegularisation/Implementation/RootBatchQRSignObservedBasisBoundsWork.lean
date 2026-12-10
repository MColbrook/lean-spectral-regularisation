module

public import SpectralRegularisation.Implementation.RootBatchQRSignBuildOriginalGroupWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedDualBudgetWork
public import SpectralRegularisation.Implementation.RootBatchContiguousPrecisionGroupsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.Packed
open Matrix WithLp DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
  NLAFastL1RecordMemory NLAFFTClientCauchyDenseCanonicalData
open scoped Matrix.Norms.L2Operator

def signOriginalLabel {n : ℕ} (level : Fin n→ℕ) (start i : ℕ) : ℕ:=if h:start+i<n then (sortedPermutation level ⟨start+i,h⟩).val else 0

theorem sign_original_entry_identify (a : MachineState) (side : Bool) {n : ℕ} (i j : Fin n) :
    signOriginalEntry a side n i.val j.val=(if side then physicalX n a j i else physicalW n a i j):=by
  cases side <;> simp [signOriginalEntry,signOriginalMatrixPort,signGatherCoordinate,physicalX,physicalW,rawMatrix,Nat.mul_comm]

theorem observed_group_entry_bound {p : Parameters} {A B : CMatrix p.n} {r : ℕ} {ref ready f : MachineState}
    (obs : RoundObservation p A B r ref ready f) (flag : f.indices 114016=2) (side : Bool) (a : MachineState)
    (sameX : physicalX p.n a=physicalX p.n ref) (sameW : physicalW p.n a=physicalW p.n ref) :
    let level:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    let lev:=orderedLevel level
    ∀ g : Fin (groupCount lev),∀ i : Fin (groupSize lev g),∀ j : Fin p.n,
      ‖signOriginalEntry a side p.n (signOriginalLabel level (runStart lev g) i.val) j.val‖≤signMatrixScale (2^(groupLevel lev g)) side:=by
  intro level lev g i j
  let atRank:=NLARootBatch.OccupiedGroups.column lev g i
  let label:=sortedPermutation level atRank
  have range : runStart lev g+i.val<p.n:=atRank.isLt
  have entry : signOriginalLabel level (runStart lev g) i.val=label.val:=by simp [signOriginalLabel,range,label,atRank,NLARootBatch.OccupiedGroups.column]
  rw [entry,sign_original_entry_identify]
  have eqb : 2^(lev atRank)=2^(groupLevel lev g):=congrArg (fun u : ℕ=>(2:ℕ)^u) (column_level lev (ordered_level_antitone level) g i)
  have dual := (sorted_dual_bounds obs flag).2 atRank
  have xr := actual_dual_scales obs label
  cases side
  · change ‖physicalW p.n a label j‖≤groupScale (2^(groupLevel lev g))
    rw [sameW]
    have coord : ‖physicalW p.n ref label j‖≤rowLength (physicalW p.n ref) label:=PiLp.norm_apply_le (toLp 2 (fun k=>physicalW p.n ref label k)) j
    apply coord.trans;simpa only [←eqb,groupScale,lev,level,label] using dual.1
  · change ‖physicalX p.n a j label‖≤1
    rw [sameX]
    have coord : ‖physicalX p.n ref j label‖≤colLength (physicalX p.n ref) label:=PiLp.norm_apply_le (toLp 2 (fun k=>physicalX p.n ref k label)) j
    exact coord.trans xr.2.1
end NLARootBatch.Packed
end
