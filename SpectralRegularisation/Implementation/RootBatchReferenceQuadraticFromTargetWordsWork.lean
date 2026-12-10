module

public import SpectralRegularisation.Implementation.RootBatchReferenceMeasuredModelWordWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1000000
namespace NLARootBatch.MomentGeometry
open Matrix DeterministicSpectralRegularisation NLALocalIterationMixedMomentContraction NLARootBatch.LocalTarget
open scoped BigOperators
def tailBankMatrix {v:ℕ}(mem:ℕ→ℝ)(out:ℕ)(i j:Fin v):ℂ:=NLAPolynomialDegree.readComplex mem out (i.val*v+j.val)
def tailBankWeights {v:ℕ}(mem:ℕ→ℝ)(out:ℕ)(i:Fin v):ℂ:=NLAPolynomialDegree.readComplex mem out i.val
theorem feature_pair_read {T r s M:ℕ}(le:r≤M)(mem:ℕ→ℝ)(out:ℕ)(a b:FeatureIndex T r s):
    tailBankMatrix mem out (physicalFeatureIndex le a) (physicalFeatureIndex le b)=
    NLAPolynomialDegree.readComplex mem (localWord out ((T+1)*1681) (M*s) (featurePairEntry a b)) 0:=by
  change NLAPolynomialDegree.readComplex mem out (featureAddress M a*localMomentWidth T M s+featureAddress M b)=
    NLAPolynomialDegree.readComplex mem (out+2*((featureGroup a*(M*s)+featureInGroup a)*localMomentWidth T M s+(featureGroup b*(M*s)+featureInGroup b))) 0
  rw [feature_group_word M a,feature_group_word M b]
  simp only [NLAPolynomialDegree.readComplex,Nat.mul_zero,Nat.add_zero]
theorem quadratic_from_target_words {n k d r τ M:ℕ}(x:Fin k→ℂ)(U:Fin k→Fin r→ℂ)(c:Fin r→ℂ)(z:ℂ)
    (P:ℝ)(np:1≤n)(pos:0<P)(rr:r≤n)(kn:k≤n)(rM:r≤M)
    (rad:∀i,‖x i‖≤2)(zr:‖z‖≤2)(sep:∀i j:Fin k,i≠j→((2:ℝ)^τ)⁻¹≤‖x i-x j‖)
    (unit:∀i a,‖U i a‖≤2)(energy:∀a,‖c a‖≤8*Real.sqrt n*(2:ℝ)^τ*P)(low:∀i,‖lowCoordinate x U c z i‖≤(2:ℝ)^τ*P)
    (R:Matrix (Fin d) (Fin k) ℂ)(p:MachineState)(axes:ℕ→Axis)(out coeff A D W:ℕ)
    (memBefore memAfter:ℕ→ℝ):
    let T:=τ+14
    let s:=taylorDepth τ n
    let v:=localMomentWidth T M s
    let gram:=tailBankMatrix (v:=v) memAfter out
    let weights:=tailBankWeights (v:=v) memAfter coeff
    TargetAxisData x z T (r*s) (M*s) W (p.indices 190565) (p.indices 190566) axes →
    NearChoice x z T p →
    (∀i j:ActiveAtlasTerm k r s T,i.active x z → j.active x z →
      ‖i.entry memBefore A D W j-gramVectorPair (Rᴴ*R) (i.vector x U) (j.vector x U)‖≤128*(k:ℝ)^2*((2:ℝ)^(momentPrecision τ n))⁻¹) →
    (∀e:LocalEntry,e.valid ((T+1)*1681) (M*s) → NLAPolynomialDegree.readComplex memAfter
      (localWord out ((T+1)*1681) (M*s) e) 0=modelWord out ((T+1)*1681) (M*s) A D axes memBefore e) →
    (∀i:FeatureIndex T r s,weights (physicalFeatureIndex rM i)=featureWeight x U c z i) →
    (∀j:Fin v,(∀i:FeatureIndex T r s,j≠physicalFeatureIndex rM i) → weights j=0) →
    |(quadraticForm gram weights).re-vectorSquare (fun t=>∑i,R t i*expandedCoordinate x U c z T s i)|<P^2/1000:=by
  classical
  intro T s v gram weights scene near entries stored values padding
  let F:=FeatureIndex T r s
  let enumerate:Fin (Fintype.card F)≃F:=(Fintype.equivFin F).symm
  let emb:=fun i:Fin (Fintype.card F)=>physicalFeatureIndex rM (enumerate i)
  have inject:Function.Injective emb:=(physical_feature_injective rM).comp enumerate.injective
  have empty(j:Fin v)(no:∀i,j≠emb i):weights j=0:=padding j (fun i e=>no (enumerate.symm i) (by simpa [emb] using e))
  apply (measured_padded_quadratic x U c z P np pos rr rad zr sep unit energy low enumerate R emb inject gram weights (fun i=>values (enumerate i)) empty ?_).2
  intro i j li lj
  let a:=enumerate i
  let b:=enumerate j
  have va:=feature_in_group_fits rM a
  have vb:=feature_in_group_fits rM b
  have valid:(featurePairEntry a b).valid ((T+1)*1681) (M*s):=⟨va.1,vb.1,va.2,vb.2⟩
  have eq:gram (emb i) (emb j)=modelWord out ((T+1)*1681) (M*s) A D axes memBefore (featurePairEntry a b):=
    (feature_pair_read rM memAfter out a b).trans (stored (featurePairEntry a b) valid)
  rw [eq,gram_vector_pair]
  have bound:=measured_model_word x U c z p axes scene near sep out A D memBefore (Rᴴ*R) _ entries a b
    (fun zero=>li ((values a).trans zero)) (fun zero=>lj ((values b).trans zero))
  exact bound.trans (by gcongr)
end NLARootBatch.MomentGeometry
end
