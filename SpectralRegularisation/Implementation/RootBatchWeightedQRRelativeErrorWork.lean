module

public import SpectralRegularisation.Implementation.RootAssemblyQRActualVectorGuaranteesWork
public import SpectralRegularisation.Implementation.RootAssemblyQRSortedRatesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLAIndividualReferenceSelector
open scoped Matrix.Norms.L2Operator BigOperators
theorem qr_weight_small {n b:ℕ} (hn:2≤n) (floor:(2*n)^4≤2^b) {w:EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ}
    (cap:‖w‖≤((2^b:ℕ):ℝ)): (columnAccuracy b)^8*‖w‖≤1/(1000000*(n:ℝ)):=by
  let scale:ℝ:=2^b
  have pos:0<scale:=by dsimp [scale];positivity
  have S:((2:ℝ)*n)^4≤scale:=by dsimp [scale];exact_mod_cast floor
  have N:(2:ℝ)≤n:=by exact_mod_cast hn
  have ss:(256:ℝ)≤scale:=le_trans (by nlinarith only [show (4:ℝ)^4≤(2*(n:ℝ))^4 from pow_le_pow_left₀ (by norm_num) (by linarith only [N]) 4]) S
  have nn:(n:ℝ)≤scale:=by
    have t:(2:ℝ)*n≤(2*(n:ℝ))^4:=by have:=pow_le_pow_right₀ (a:=2*(n:ℝ)) (by linarith only [N]:1≤2*(n:ℝ)) (show 1≤4 by decide);simpa using this
    linarith only [N,t,S]
  have cap':‖w‖≤scale:=by simpa [scale] using cap
  have num:(1000000:ℝ)*(n:ℝ)≤scale^7:=by
    have sixth:(256:ℝ)^6≤scale^6:=pow_le_pow_left₀ (by norm_num) ss 6
    nlinarith only [mul_le_mul_of_nonneg_right (show (1000000:ℝ)≤scale^6 by linarith only [sixth]) (le_of_lt pos),nn]
  change scale⁻¹^8*‖w‖≤_
  have eq:scale⁻¹^8*scale=1/scale^7:=by field_simp
  apply le_trans (mul_le_mul_of_nonneg_left cap' (by positivity));rw [eq]
  exact one_div_le_one_div_of_le (by positivity) num
theorem observed_qr_reconstruction_ppm {p:Parameters} {A base:CMatrix p.n} {k:ℕ} {a ready chosen:MachineState}
    (obs:RoundObservation p A base k a ready chosen) (flag:chosen.indices 114016=2) (side:Bool) (Q R:CMatrix p.n):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let e:=sortedPermutation lv
    let b:=fun i=>2^orderedLevel lv i
    let X:=physicalX p.n a
    let W:=physicalW p.n a
    let S:=observedBasisMatrix side X W lv
    QRPrefix le_rfl (fun i=>observedSource side X W (e i)) b Q R →
    ∀ y:EuclideanSpace ℂ (Fin p.n),‖columnMap (Q*R) y-columnMap S y‖≤‖columnMap S y‖/1000000:=by
  intro lv e b X W S cert y
  have err:=(observed_vector_guarantees obs flag side Q R cert).2.1 y
  have cap:=(observed_sorted_qr_columns obs flag side).2.2.1
  have floor:=(sorted_rate_inputs obs flag).2.1
  have sum:(∑ i:Fin p.n,(columnAccuracy (b i))^8*‖observedDual side X W (e i)‖)≤1/1000000:=by
    calc _≤∑ _i:Fin p.n,1/(1000000*(p.n:ℝ)):=Finset.sum_le_sum (fun i _=>qr_weight_small p.order (floor i) (cap i))
         _=1/1000000:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];field_simp [show (p.n:ℝ)≠0 by have:=p.order;positivity]
  have h:=mul_le_mul_of_nonneg_right sum (norm_nonneg (columnMap S y))
  linarith only [err,h]
end NLARootMixedQR
end
