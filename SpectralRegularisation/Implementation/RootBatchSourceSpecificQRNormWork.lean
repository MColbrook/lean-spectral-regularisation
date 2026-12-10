module

public import SpectralRegularisation.Implementation.RootBatchExactTargetCoordinateNormWork
public import SpectralRegularisation.Implementation.RootBatchWeightedQRRelativeErrorWork
public import SpectralRegularisation.Implementation.RootBatchObservedQRStrongGramWork
public import SpectralRegularisation.Implementation.RootBatchPhysicalQRNormTightWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.ExactHead
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Packed
  NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision NLARootBatch.PrecisionGroups NLARootMixedQR
  NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector NLARootBatch.MomentConstruction
open scoped Matrix.Norms.L2Operator
theorem actual_coordinate_norm_comparison {p:Parameters} {r l k:ℕ} {A base:CMatrix p.n} {a ready chosen:MachineState}
    (obs:RoundObservation p A base k a ready chosen) (flag:chosen.indices 114016=2) (D:SourceData p.n r l) (z:Fin p.n→ℂ) (pick:Selected D z)
    (X:D.X₀=physicalX p.n a) (W:D.W₀=physicalW p.n a) (side:Bool) (Q R:CMatrix p.n):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let e:=sortedPermutation lv
    let bits:=fun i=>2^orderedLevel lv i
    QRPrefix le_rfl (fun i=>observedSource side (physicalX p.n a) (physicalW p.n a) (e i)) bits Q R →
    ∀ j:Fin p.n,let y:=physicalCoordinates D z pick lv side j
      let P:=actualTargetNorm D (z j) (pick.rc j) (pick.lr j) side
      |‖columnMap (Q*R) y‖-P|≤P/1000000 ∧ |‖columnMap R y‖-P|≤P/10000:=by
  intro lv e bits cert j y P
  let B:=observedBasisMatrix side (physicalX p.n a) (physicalW p.n a) lv
  have id:‖columnMap B y‖=P:=by
    change ‖columnMap (observedBasisMatrix side (physicalX p.n a) (physicalW p.n a) lv) y‖=_
    rw [←X,←W];exact physical_coordinate_source_norm D z pick lv side j
  have close:=observed_qr_reconstruction_ppm obs flag side Q R cert y
  change ‖columnMap (Q*R) y-columnMap B y‖≤‖columnMap B y‖/1000000 at close
  have proj:= (abs_norm_sub_norm_le (columnMap (Q*R) y) (columnMap B y)).trans close
  rw [id] at proj
  have gram:=actual_sorted_gram_ppm ready Q R _ cert
  have iso:=qr_norm_comparison_ten_ppm (by have:=p.order;omega) Q gram (columnMap R y)
  have mul:Matrix.toEuclideanCLM (𝕜:=ℂ) Q (columnMap R y)=columnMap (Q*R) y:=by
    change Matrix.toEuclideanCLM (𝕜:=ℂ) Q (Matrix.toEuclideanCLM (𝕜:=ℂ) R y)=Matrix.toEuclideanCLM (𝕜:=ℂ) (Q*R) y
    rw [map_mul];rfl
  rw [mul] at iso
  obtain ⟨i1,i2⟩:=abs_le.mp iso
  obtain ⟨p1,p2⟩:=abs_le.mp proj
  have pos:0≤P:=id ▸ norm_nonneg _
  refine ⟨proj,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [i1,i2,p1,p2,pos]
end NLARootBatch.ExactHead
end
