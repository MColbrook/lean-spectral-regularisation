module

public import SpectralRegularisation.Implementation.RootBatchStaticCheckpointDenseRIntervalsWork
public import SpectralRegularisation.Implementation.RootBatchSetupExponentBalanceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000
namespace NLARootBatch.MomentConstruction
open NLARootBatch.ReferenceTransport NLARootBatch.ExactHead NLARootPhaseParameters
  NLARootBatch.MomentGeometry

def stoppedStaticInitializationClock (c guard n L groups d τ : ℕ) : ℕ :=
  ((c+3000)*(n+1)^2+36*n+144)+1+
  (10+1000*(n+1)^2+1000*((n+1)^2+(n+1)*(2048*n*L+3)))+1+
  (161625000*n^2*L+140*(n+1)^2+2*sideCost n L 1+observedGramClock n groups d τ+21+
    integerBankClock n d (momentPrecision τ n))+1+(525500*n^2*L+8+guard)

theorem observed_and_integer_initialization_clock (n L groups d τ : ℕ) (n1 : 1≤n)
    (gn : groups≤n) (dn : d≤n) (logN : Nat.clog 2 (2*n)≤L) :
    observedGramClock n groups d τ+integerBankClock n d (momentPrecision τ n)≤
      200000000*n^2*(τ+14)*(L+1) := by
  let H:=(τ+14)*(L+1)
  let E:=n^2*H
  let b:=momentPackingBits n (momentPrecision τ n)
  have H1:1≤H:=one_le_mul_of_one_le_of_one_le (by omega) (by omega)
  have n2:1≤n^2:=one_le_pow₀ n1
  have E1:1≤E:=one_le_mul_of_one_le_of_one_le n2 H1
  have hE:H≤E:=by dsimp [E];nlinarith only [n2,Nat.zero_le H]
  have nSq:n≤n^2:=by nlinarith only [n1]
  have nE:n≤E:=nSq.trans (Nat.le_mul_of_pos_right (n^2) H1)
  have Lh:L≤H:=by
    apply (Nat.le_succ L).trans
    simpa only [one_mul] using Nat.mul_le_mul_right (L+1) (show 1≤τ+14 by omega)
  have LE:L≤E:=Lh.trans hE
  have bits:b≤20000*H:=by
    dsimp [b,momentPackingBits,momentPrecision,H]
    calc
      _ ≤4096*(τ+L+64)+20*L+64:=by gcongr
      _ ≤_:=by ring_nf;omega
  have bitE:b≤20000*E:=bits.trans (Nat.mul_le_mul_left _ hE)
  have product:n*n*(b+1)≤20001*E:=by
    calc
      _ ≤n*n*(20001*H):=Nat.mul_le_mul_left _ (by omega)
      _ =_:=by dsimp [E];ring
  have product0:n^2*b≤20000*E:=by
    calc
      _ ≤n^2*(20000*H):=Nat.mul_le_mul_left _ bits
      _ =_:=by dsimp [E];ring
  have small:n^2≤E:=by dsimp [E];nlinarith only [H1,Nat.zero_le (n^2)]
  have ld:Nat.clog 2 (d+1)≤L:=
    (Nat.clog_mono_right 2 (by omega : d+1≤2*n)).trans logN
  have observed:observedGramClock n groups d τ≤170000000*E:=by
    unfold observedGramClock
    change 13*groups+8*Nat.clog 2 (2*n)+11*Nat.clog 2 (d+1)+64+
      2*(3*Nat.clog 2 (2*n)+18+4200*n*n*(b+1))≤_
    nlinarith only [gn,nE,LE,E1,logN,ld,product]
  have remain:(n-d)*(n-d)≤n^2:=by
    simpa only [pow_two] using Nat.mul_le_mul (Nat.sub_le n d) (Nat.sub_le n d)
  have integers:integerBankClock n d (momentPrecision τ n)≤16000000*E:=by
    calc
      _ ≤3*L+9*b+98+4*n^2*(7*(26*b)+26):=by
        unfold integerBankClock
        change 3*Nat.clog 2 (2*n)+9*b+98+4*((n-d)*(n-d))*(7*(26*b)+26)≤_
        gcongr
      _ ≤_:=by nlinarith only [LE,bitE,E1,product0,small]
  change _≤200000000*(n^2)*((τ+14))*(L+1)
  have bound:observedGramClock n groups d τ+integerBankClock n d (momentPrecision τ n)≤200000000*E:=by
    omega
  simpa only [E,H,mul_assoc] using bound

theorem stopped_static_initialization_clock_bound (c guard n L groups d τ : ℕ) (n1 : 1≤n)
    (L1 : 1≤L) (gn : groups≤n) (dn : d≤n) (logN : Nat.clog 2 (2*n)≤L) :
    stoppedStaticInitializationClock c guard n L groups d τ≤
      (4*c+guard+1000000000)*n^2*(τ+14)*(L+1) := by
  let E:=n^2*(τ+14)*(L+1)
  have e1:1≤E:=by
    dsimp [E]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ n1) (by omega)) (by omega)
  have nl:n^2*L≤E:=by dsimp [E];nlinarith only [Nat.zero_le (n^2),Nat.zero_le (n^2*L),Nat.zero_le τ]
  have nn:n^2≤E:=(Nat.le_mul_of_pos_right (n^2) L1).trans nl
  have nE:n≤E:=(by nlinarith only [n1] : n≤n^2).trans nn
  have nL:n*L≤E:=(Nat.mul_le_mul_right L (by nlinarith only [n1] : n≤n^2)).trans nl
  have square:(n+1)^2≤4*n^2:=by nlinarith only [n1]
  have next:n+1≤2*n:=by omega
  have sClock:sideCost n L 1≤10000000*E:=by
    unfold sideCost
    norm_num
    nlinarith only [nl,nn,nE,nL,e1]
  have rescan:10+1000*(n+1)^2+1000*((n+1)^2+(n+1)*(2048*n*L+3))≤10000000*E:=by
    calc
      _ ≤10+1000*(4*n^2)+1000*(4*n^2+(2*n)*(2048*n*L+3)):=by gcongr
      _ ≤_:=by nlinarith only [nl,nn,nE,e1]
  have starter:(c+3000)*(n+1)^2≤4*(c+3000)*E:=by
    calc
      _ ≤(c+3000)*(4*n^2):=Nat.mul_le_mul_left _ square
      _ ≤4*(c+3000)*E:=by nlinarith only [Nat.mul_le_mul_left (4*(c+3000)) nn]
  have grammar:=observed_and_integer_initialization_clock n L groups d τ n1 gn dn logN
  have gm:observedGramClock n groups d τ+integerBankClock n d (momentPrecision τ n)≤200000000*E:=by
    simpa only [E,mul_assoc] using grammar
  have guardBill:guard≤guard*E:=Nat.le_mul_of_pos_right guard e1
  unfold stoppedStaticInitializationClock
  have regroup:(4*c+guard+1000000000)*n^2*(τ+14)*(L+1)=(4*c+guard+1000000000)*E:=by
    dsimp [E];ring
  rw [regroup]
  nlinarith only [starter,rescan,sClock,gm,nl,nn,nE,e1,guardBill]

theorem stopped_static_initialization_amortized (c guard n L groups d τ : ℕ) (n1 : 1≤n)
    (L1 : 1≤L) (gn : groups≤n) (dn : d≤n) (logN : Nat.clog 2 (2*n)≤L)
    (tauUpper : (τ:ℝ)≤2*(n:ℝ)^(23/192:ℝ)) :
    (stoppedStaticInitializationClock c guard n L groups d τ:ℝ)/(phaseK n:ℝ)≤
      (16*((4*c+guard+1000000000:ℕ):ℝ))*(n:ℝ)^(1+545/576:ℝ)*((L:ℝ)+1) := by
  have raw:=stopped_static_initialization_clock_bound c guard n L groups d τ n1 L1 gn dn logN
  have realRaw:(stoppedStaticInitializationClock c guard n L groups d τ:ℝ)≤
      ((4*c+guard+1000000000:ℕ):ℝ)*(n:ℝ)^2*((τ:ℝ)+14)*((L:ℝ)+1):=by exact_mod_cast raw
  have kpos:(0:ℝ)<phaseK n:=by exact_mod_cast phaseK_positive n
  have phase:=reference_setup_phase_balance n τ n1 tauUpper
  calc
    _ ≤(((4*c+guard+1000000000:ℕ):ℝ)*(n:ℝ)^2*((τ:ℝ)+14)*((L:ℝ)+1))/(phaseK n:ℝ):=
      div_le_div_of_nonneg_right realRaw kpos.le
    _ =((4*c+guard+1000000000:ℕ):ℝ)*((n:ℝ)^2*((τ:ℝ)+14)/(phaseK n:ℝ))*((L:ℝ)+1):=by ring
    _ ≤((4*c+guard+1000000000:ℕ):ℝ)*(16*(n:ℝ)^(1+545/576:ℝ))*((L:ℝ)+1):=by gcongr
    _ =_:=by ring
#print axioms observed_and_integer_initialization_clock
#print axioms stopped_static_initialization_clock_bound
#print axioms stopped_static_initialization_amortized
end NLARootBatch.MomentConstruction
end
