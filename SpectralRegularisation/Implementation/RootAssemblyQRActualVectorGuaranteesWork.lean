module

public import SpectralRegularisation.Implementation.RootAssemblyQRObservedColumnInputsWork
public import SpectralRegularisation.Implementation.RootAssemblyQRAllVectorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLAIndividualReferenceSelector
open scoped Matrix.Norms.L2Operator InnerProduct BigOperators

def observedBasisMatrix {n:ℕ} (left:Bool) (X W:CMatrix n) (levels:Fin n→ℕ):CMatrix n:=
  fun r i=>observedSource left X W (sortedPermutation levels i) r

theorem observed_vector_guarantees {p:Parameters} {A base:CMatrix p.n} {k:ℕ} {s ready f:MachineState}
    (obs:RoundObservation p A base k s ready f) (flag:f.indices 114016=2) (left:Bool) (Q R:CMatrix p.n):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let e:=sortedPermutation levels
    let bits:=fun i=>2^orderedLevel levels i
    let X:=physicalX p.n s
    let W:=physicalW p.n s
    let source:=observedBasisMatrix left X W levels
    QRPrefix le_rfl (fun i=>observedSource left X W (e i)) bits Q R →
      R.IsUpperTriangular ∧
      (∀ y:EuclideanSpace ℂ (Fin p.n),‖columnMap (Q*R) y-columnMap source y‖ ≤
        (∑ i,(columnAccuracy (bits i))^8*‖observedDual left X W (e i)‖)*‖columnMap source y‖) ∧
      (∀ minimum:ℕ,(∀ i,minimum≤bits i) → ‖(Qᴴ*Q-1:CMatrix p.n)‖≤(p.n:ℝ)*(columnAccuracy minimum)^2):=by
  intro levels e bits X W source cert
  obtain ⟨biorth,_,_,_,_⟩:=observed_sorted_qr_columns obs flag left
  have basis (i:Fin p.n):(WithLp.toLp 2 (fun j=>source j i):EuclideanSpace ℂ (Fin p.n))=observedSource left X W (e i):=rfl
  have qr:QRPrefix le_rfl (fun i=>WithLp.toLp 2 (fun j=>source j i)) bits Q R:=cert
  have evaluation (i j:Fin p.n):observedDual left X W (e i) (WithLp.toLp 2 (fun r=>source r j))=if i=j then 1 else 0:=by
    rw [basis];exact biorth i j
  let all := all_vector_qr_estimates source Q R bits (fun i=>observedDual left X W (e i))
  exact ⟨cert.upper,(all 0 (fun _=>Nat.zero_le _) evaluation qr).1,fun m h=>(all m h evaluation qr).2⟩
end NLARootMixedQR
end
