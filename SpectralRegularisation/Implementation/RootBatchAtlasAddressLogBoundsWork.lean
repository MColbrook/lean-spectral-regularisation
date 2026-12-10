module

public import SpectralRegularisation.Implementation.RootBatchAtlasPhaseClockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 26000
namespace NLARootBatch.MomentGeometry
open NLARootBatch.MomentConstruction NLARootBatch.ExactHead NLARootPhaseParameters

/-- Bound all address logarithms in the actual original atlas tariff by
the starting frontier logarithm and the original precision parameter. -/
theorem original_atlas_address_logs (n k r B L : ℕ) (n1 : 1≤n) (kn : k≤n)
    (rn : r≤16*n) (logN : Nat.clog 2 (2*n)≤L) :
    let H:=Nat.clog 2 (B+1)+8*L+77
    Nat.clog 2 (k+1)≤H ∧ Nat.clog 2 (B+1)≤H ∧
    Nat.clog 2 (productSlabEnd
      (B+featureSlabSize (spatialCutoff n+14) k (r*taylorDepth (spatialCutoff n) n))
      k (r*taylorDepth (spatialCutoff n) n) ((spatialCutoff n+14)+1)+1)≤H := by
  intro H
  let P:ℕ:=2^L
  let e:ℕ:=2*L+18
  let E:ℕ:=2^e
  let τ:=spatialCutoff n
  let q:=r*taylorDepth τ n
  have P1:1≤P:=Nat.succ_le_of_lt (by dsimp [P];positivity)
  have E1:1≤E:=Nat.succ_le_of_lt (by dsimp [E];positivity)
  have np:n≤P:=by
    have h:2*n≤2^L:=(Nat.le_pow_clog (by decide : 1<2) (2*n)).trans
      (Nat.pow_le_pow_right (by decide) logN)
    dsimp [P];omega
  have lp0:∀v:ℕ,v≤2^v:=by
    intro v
    induction v with
    | zero=>norm_num
    | succ v ih=>
      have positive:0<(2:ℕ)^v:=by positivity
      rw [pow_succ];omega
  have lp:L≤P:=lp0 L
  have tp:τ≤P:=by
    exact Nat.pow_le_pow_right (by decide) ((tau_exponent_cost n).trans logN)
  have pe:P≤E:=by
    dsimp [P,E]
    apply Nat.pow_le_pow_right (by decide)
    dsimp [e];omega
  have ke:k≤E:=(kn.trans np).trans pe
  have te:τ+14+1≤E:=by
    calc
      _ ≤16*P:=by omega
      _ =2^(L+4):=by dsimp [P];rw [pow_add];norm_num;ring
      _ ≤2^e:=Nat.pow_le_pow_right (by decide) (by dsimp [e];omega)
  have sp:taylorDepth τ n≤4096*P:=by
    unfold taylorDepth
    calc
      _ ≤128*(τ+L+20):=by gcongr
      _ ≤4096*P:=by omega
  have qp:q≤65536*P^2:=by
    dsimp [q]
    calc
      _ ≤(16*P)*(4096*P):=Nat.mul_le_mul (rn.trans (Nat.mul_le_mul_left 16 np)) sp
      _ =_:=by ring
  have qe:q≤E:=by
    calc
      _ ≤65536*P^2:=qp
      _ =2^(L*2+16):=by dsimp [P];rw [pow_add,pow_mul];norm_num;ring
      _ ≤2^e:=Nat.pow_le_pow_right (by decide) (by dsimp [e];omega)
  have F1:1≤E^4:=Nat.succ_le_of_lt (by positivity)
  have features:featureSlabSize (τ+14) k q≤2*E^4:=by
    unfold featureSlabSize
    calc
      _ ≤2*(E*E*E*E):=by gcongr
      _ =_:=by ring
  have products:((τ+14+1)*k*q)*productSlotSize k q≤14*E^4:=by
    unfold productSlotSize
    calc
      _ ≤(E*E*E)*(2*E+12*E):=by gcongr
      _ =_:=by ring
  have addr:productSlabEnd (B+featureSlabSize (τ+14) k q) k q (τ+14+1)+1≤
      (B+1)*32*E^4:=by
    unfold productSlabEnd
    calc
      _ ≤B+2*E^4+14*E^4+1:=by gcongr
      _ ≤(B+1)*32*E^4:=by nlinarith only [F1,Nat.zero_le B]
  have power:(B+1)*32*E^4≤2^(Nat.clog 2 (B+1)+8*L+77):=by
    calc
      _ ≤(2^(Nat.clog 2 (B+1)))*2^5*(2^e)^4:=by
        change (B+1)*32*(2^e)^4≤_
        gcongr
        · exact Nat.le_pow_clog (by decide) (B+1)
        · norm_num
      _ =_:=by
        rw [←pow_mul,←pow_add,←pow_add]
        congr 1
        dsimp [e];omega
  have lk:Nat.clog 2 (k+1)≤L:=
    (Nat.clog_mono_right 2 (by omega : k+1≤2*n)).trans logN
  refine ⟨by dsimp [H];omega,by dsimp [H];omega,?_⟩
  exact Nat.clog_le_of_le_pow (addr.trans power)

/-- Only the true starting frontier needs an allocation bound; all three
logarithms in the complete atlas tariff follow from it. -/
theorem complete_original_atlas_phase_clock (n k r B L c : ℕ) (n1 : 1≤n) (kn : k≤n)
    (rank : r≤phaseK n+1) (rn : r≤16*n) (logN : Nat.clog 2 (2*n)≤L)
    (baseLog : Nat.clog 2 (B+1)≤c*(L+1))
    (tauUpper : (spatialCutoff n:ℝ)≤2*(n:ℝ)^(23/192:ℝ)) :
    (completeAtlasClock (spatialCutoff n+14) n k r (taylorDepth (spatialCutoff n) n) B
      (momentPrecision (spatialCutoff n) n):ℝ)≤
      (atlasPhaseConstant (c+77):ℝ)*(n:ℝ)^(1+545/576:ℝ)*((L:ℝ)+1)^3 := by
  obtain ⟨lk,lb,ls⟩:=original_atlas_address_logs n k r B L n1 kn rn logN
  apply complete_atlas_phase_clock n k r (spatialCutoff n) B
    (Nat.clog 2 (B+1)+8*L+77) L (c+77) n1 kn rank logN ?_ tauUpper lk lb ls
  nlinarith only [baseLog,Nat.zero_le c,Nat.zero_le L]
#print axioms original_atlas_address_logs
#print axioms complete_original_atlas_phase_clock
end NLARootBatch.MomentGeometry
end
