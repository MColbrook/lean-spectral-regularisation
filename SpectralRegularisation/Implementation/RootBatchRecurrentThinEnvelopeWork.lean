module

public import SpectralRegularisation.Implementation.RootBatchRecurrentThinTotalPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.ReferencePrecision
  NLARootLocalStagePotential NLARootIndividualReference NLAIndividualReferenceSelector

theorem recurrent_log_dimension (p : Parameters) : Nat.clog 2 (322*p.n)≤p.L+8 := by
  have loglim:Nat.clog 2 (2*p.n)≤p.L:=(level_floors p).2.1
  have initial:2*p.n≤(2:ℕ)^(Nat.clog 2 (2*p.n)):=Nat.le_pow_clog (by decide) _
  have base:2*p.n≤2^p.L:=by
    apply initial.trans
    gcongr
  apply Nat.clog_le_of_le_pow
  calc 322*p.n ≤ 256*(2*p.n):=by omega
       _ ≤ 256*2^p.L:=Nat.mul_le_mul_left 256 base
       _ = 2^(p.L+8):=by rw [pow_add];norm_num;ring

/-- The sharper directory count makes a rank-varying rebuild quadratic in
its low rank and linear in n, up to the stated precision logarithm. -/
theorem recurrent_thin_tariff_envelope (n L w k : ℕ)
    (width : w≤k+1) (logarithm : Nat.clog 2 (322*n)≤L+9) :
    recurrentThinTariff n L w ≤ 4000000*n*(L+1)*(k+2)^2 := by
  let E:=(L+1)*(k+2)^2
  have oneSq:1≤(k+2)^2:=Nat.succ_le_of_lt (by positivity)
  have kSq:k+2≤(k+2)^2:=by nlinarith
  have oneE:1≤E:=Nat.succ_le_of_lt (by dsimp [E];positivity)
  have sqE:(k+2)^2≤E:=by dsimp [E];nlinarith
  have wE:w≤E:=by omega
  have w1:w+1≤k+2:=by omega
  have wSq:(w+1)^2≤E:=(Nat.pow_le_pow_left w1 2).trans sqE
  have LE:L≤E:=by dsimp [E];nlinarith
  have product:L*(w+1)≤E:=by
    apply (Nat.mul_le_mul (Nat.le_succ L) (w1.trans kSq)).trans
    rfl
  have count:Nat.clog 2 (322*n)+1≤10*E:=by
    have : L+10≤10*(L+1):=by omega
    have : 10*(L+1)≤10*E:=by dsimp [E];nlinarith
    omega
  have a:=Nat.mul_le_mul_left n wE
  have b:=Nat.mul_le_mul_left n oneE
  have c:=Nat.mul_le_mul_left n LE
  have d:=Nat.mul_le_mul_left n wSq
  have e:=Nat.mul_le_mul_left n product
  have f:=Nat.mul_le_mul_left n count
  unfold recurrentThinTariff
  dsimp [E] at *
  nlinarith only [a,b,c,d,e,f]

theorem observed_recurrent_thin_envelope {p : Parameters} {A base : CMatrix p.n}
    {j r l k : ℕ} {a ready s : MachineState}
    (obs : RoundObservation p A base j a ready s) (flag : s.indices 114016=2)
    (D : SourceData p.n r l) (matchW : D.W₀=physicalW p.n a) (side : Bool)
    (width : numeratorWidth side r l≤k+1) :
    let levels:=fun i : Fin p.n=>recordLevel p.L (weight ready i)
    (∑ g∈Finset.range (NLARootBatch.OccupiedGroups.groupCount
      (NLARootBatch.PrecisionGroups.orderedLevel levels)),thinPriceAt D side levels g)≤
      4000000*p.n*(p.L+1)*(k+2)^2 := by
  intro levels
  exact (recurrent_thin_total_price obs flag D matchW side).trans
    (recurrent_thin_tariff_envelope _ _ _ _ width (by have:=recurrent_log_dimension p;omega))

/-- The two rebuilt sides and controller instructions are summed at the
actual increasing ranks; no factor n is charged for a precision group. -/
theorem recurrent_thin_horizon (n L q : ℕ) (n1 : 1≤n)
    (logarithm : Nat.clog 2 (322*n)≤L+9) :
    (∑ j∈Finset.range q,(2*recurrentThinTariff n L (j+1)+3))≤
      8000003*n*(L+1)*q*(q+2)^2 := by
  have each (j : ℕ) (hj : j∈Finset.range q) :
      2*recurrentThinTariff n L (j+1)+3≤8000003*n*(L+1)*(q+2)^2 := by
    have price:=recurrent_thin_tariff_envelope n L (j+1) q
      (by have:=Finset.mem_range.mp hj;omega) logarithm
    have positive : 1≤n*(L+1)*(q+2)^2:=Nat.succ_le_of_lt (by positivity)
    nlinarith only [price,positive]
  apply (Finset.sum_le_sum each).trans
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
  exact le_of_eq (by ring)
#print axioms recurrent_log_dimension
#print axioms recurrent_thin_tariff_envelope
#print axioms observed_recurrent_thin_envelope
#print axioms recurrent_thin_horizon
end NLARootBatch.ReferenceTransport
end
