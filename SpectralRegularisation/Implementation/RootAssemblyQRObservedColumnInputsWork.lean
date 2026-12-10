module

public import SpectralRegularisation.Implementation.RootAssemblyQRObservedMatrixDualWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootRecurrentSelector NLAIndividualReferenceSelector NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups
open scoped Matrix.Norms.L2Operator

theorem observed_source_norm {p:Parameters} {A base:CMatrix p.n} {k:ℕ} {s ready f:MachineState}
    (obs:RoundObservation p A base k s ready f) (left:Bool) (i:Fin p.n):
    (1/2:ℝ)≤‖observedSource left (physicalX p.n s) (physicalW p.n s) i‖ ∧
    ‖observedSource left (physicalX p.n s) (physicalW p.n s) i‖≤1:=by
  let X:=physicalX p.n s
  let W:=physicalW p.n s
  have h:=actual_dual_scales obs i
  cases left
  · exact ⟨h.1,h.2.1⟩
  · have norm:=left_source_length W i (leftScale W i) (by unfold leftScale;positivity) (adjointScaledColumn W (leftScale W) i)
      (fun j=>scaled_column_entry W (leftScale W) i j)
    change (1/2:ℝ)≤‖adjointScaledColumn W (leftScale W) i‖ ∧ ‖adjointScaledColumn W (leftScale W) i‖≤1
    rw [norm]
    exact ⟨h.2.2.1,h.2.2.2.1⟩

theorem observed_sorted_qr_columns {p:Parameters} {A base:CMatrix p.n} {k:ℕ} {s ready f:MachineState}
    (obs:RoundObservation p A base k s ready f) (flag:f.indices 114016=2) (left:Bool):
    let X:=physicalX p.n s
    let W:=physicalW p.n s
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let e:=sortedPermutation levels
    let bits:=fun i=>2^orderedLevel levels i
    let x:=fun i=>observedSource left X W (e i)
    let w:=fun i=>observedDual left X W (e i)
    (∀ i j,w i (x j)=if i=j then 1 else 0) ∧ (∀ i j:Fin p.n,i<j → bits j≤bits i) ∧
    (∀ i,‖w i‖≤((2^(bits i):ℕ):ℝ)) ∧ (∀ i,‖x i‖≤2) ∧
    (∀ (a g:MachineState) (i:Fin p.n),Column left levels a i g → physicalX p.n a=X → physicalW p.n a=W →
      qrInput p.n g=x i):=by
  intro X W levels e bits x w
  obtain ⟨order,dual,cap⟩:=observed_scaled_duals obs flag left
  refine ⟨dual,fun _ _ lt=>order lt.le,cap,fun i=>(observed_source_norm obs left (e i)).2.trans (by norm_num),?_⟩
  intro a g i h Xeq Weq
  rw [sorted_qr_input_eq left levels a i g h,Xeq,Weq]
end NLARootMixedQR
end
