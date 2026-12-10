module

public import SpectralRegularisation.Implementation.RootBatchReferenceOriginalCompleteMomentAtlasWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
namespace NLARootBatch.MomentGeometry
open NLARootBatch.MomentConstruction

theorem feature_level_clock_envelope (n k r s B b H : ℕ) (kn : k≤n) (s1 : 1≤s)
    (lk : Nat.clog 2 (k+1)≤H) (lb : Nat.clog 2 (B+1)≤H) :
    featureLevelFee k B r s≤209*(n+1)*(r*s+1)*(b+H+1) := by
  have rank:r≤r*s:=by simpa only [mul_one] using Nat.mul_le_mul_left r s1
  have model:featureLevelFee k B r s=
      k*(14*(r*s)+r*(11*Nat.clog 2 (k+1)+76)+136+11*Nat.clog 2 (B+1)+11*Nat.clog 2 (k+1))+9:=by
    unfold featureLevelFee
    ring
  calc
    _ ≤ n*(14*(r*s)+(r*s)*(11*H+76)+136+11*H+11*H)+9:=by rw [model];gcongr
    _ ≤ _:=by ring_nf;omega

theorem product_level_clock_envelope (n k q levels base b H : ℕ) (kn : k≤n)
    (ls : Nat.clog 2 (productSlabEnd base k q levels+1)≤H) :
    pricedProductLevel k q levels base b≤10000000*(n+1)*(q+1)*(b+H+1) := by
  calc
    _ ≤ 47*n+q*((n*6561)*(728*b+138)+n*(728*b+176)+n*(99*H+408)):=by
      unfold pricedProductLevel
      gcongr
    _ ≤ _:=by ring_nf;omega

theorem ticket_row_clock_envelope (k B q H : ℕ)
    (lk : Nat.clog 2 (k+1)≤H) (lb : Nat.clog 2 (B+1)≤H) :
    ticketRowRate k B q≤500*(q+1)^2*(H+1) := by
  calc
    _ ≤ 119+22*H+11*H+2*(q*q)*(111+22*H)+8*q:=by unfold ticketRowRate;gcongr
    _ ≤ _:=by ring_nf;omega

theorem setup_taylor_clock_envelope (T n k r s B p H : ℕ) (kn : k≤n) (s1 : 1≤s)
    (lk : Nat.clog 2 (k+1)≤H) (lb : Nat.clog 2 (B+1)≤H)
    (ls : Nat.clog 2 (productSlabEnd (B+featureSlabSize T k (r*s)) k (r*s) (T+1)+1)≤H) :
    taylorSetupClock T n k r s B p≤
      30000000*(n+1)*(T+1)^2*(r*s+1)^2*(momentPackingBits n p+H+1) := by
  have feature:=feature_level_clock_envelope n k r s B (momentPackingBits n p) H kn s1 lk lb
  have product:=product_level_clock_envelope n k (r*s) (T+1)
    (B+featureSlabSize T k (r*s)) (momentPackingBits n p) H kn ls
  calc
    _ ≤ (T+1)*(209*(n+1)*(r*s+1)*(momentPackingBits n p+H+1))+
        (T+1)*(10000000*(n+1)*(r*s+1)*(momentPackingBits n p+H+1)+9)+47+
        ((T+1)*((T+1)*(6561*n*(38*H+133)+10*n)+n*(120+11*H+11*H)+9)+19)+22:=by
      unfold taylorSetupClock
      gcongr
    _ ≤ _:=by ring_nf;omega

theorem whole_taylor_clock_envelope (T n k B q b H : ℕ) (kn : k≤n)
    (lk : Nat.clog 2 (k+1)≤H) (lb : Nat.clog 2 (B+1)≤H) :
    ((T+1)*((T+1)*(6561*k*ticketRowRate k B q+10*k)+k*(99*Nat.clog 2 (B+1)+252)+9)+1)≤
      4000000*(n+1)*(T+1)^2*(q+1)^2*(b+H+1) := by
  have row:=ticket_row_clock_envelope k B q H lk lb
  calc
    _ ≤ (T+1)*((T+1)*(6561*n*(500*(q+1)^2*(H+1))+10*n)+n*(99*H+252)+9)+1:=by gcongr
    _ ≤ _:=by ring_nf;omega

theorem near_atlas_clock_envelope (T n k q H : ℕ) (kn : k≤n)
    (lk : Nat.clog 2 (k+1)≤H) :
    extraNearPrice T k q≤500000*(n+1)*(T+1)*(q+1)*(H+1) := by
  calc
    _ ≤ (T+1)*(q*(6561*n*(58+11*H)+8*n)+8*n):=by unfold extraNearPrice;gcongr
    _ ≤ _:=by ring_nf;omega

def completeAtlasClock (T n k r s B p : ℕ) : ℕ :=
  taylorSetupClock T n k r s B p+
    ((T+1)*((T+1)*(6561*k*ticketRowRate k B (r*s)+10*k)+k*(99*Nat.clog 2 (B+1)+252)+9)+1)+
    extraNearPrice T k (r*s)+25*k+12

/-- The complete original-source atlas tariff is linear in the ambient
dimension after occupancy counting. Its only address-size inputs are the
three explicitly stated, charged natural-decoder logarithms. -/
theorem complete_atlas_clock_envelope (T n k r s B p H : ℕ) (kn : k≤n) (s1 : 1≤s)
    (lk : Nat.clog 2 (k+1)≤H) (lb : Nat.clog 2 (B+1)≤H)
    (ls : Nat.clog 2 (productSlabEnd (B+featureSlabSize T k (r*s)) k (r*s) (T+1)+1)≤H) :
    completeAtlasClock T n k r s B p≤
      50000000*(n+1)*(T+1)^2*(r*s+1)^2*(momentPackingBits n p+H+1) := by
  let E:=(n+1)*(T+1)^2*(r*s+1)^2*(momentPackingBits n p+H+1)
  have setup:=setup_taylor_clock_envelope T n k r s B p H kn s1 lk lb ls
  have taylor:=whole_taylor_clock_envelope T n k B (r*s) (momentPackingBits n p) H kn lk lb
  have near:=near_atlas_clock_envelope T n k (r*s) H kn lk
  have tpow:T+1≤(T+1)^2:=by nlinarith
  have qpow:r*s+1≤(r*s+1)^2:=by nlinarith
  have nearScale:500000*(n+1)*(T+1)*(r*s+1)*(H+1)≤500000*E:=by
    dsimp only [E]
    calc
      _ ≤ 500000*(n+1)*(T+1)^2*(r*s+1)^2*(momentPackingBits n p+H+1):=by gcongr;omega
      _ = _:=by ring
  have unit:1≤(T+1)^2*(r*s+1)^2*(momentPackingBits n p+H+1):=Nat.succ_le_of_lt (by positivity)
  have dimension:n+1≤E:=by
    have h:=Nat.mul_le_mul_left (n+1) unit
    simpa only [E,mul_one,mul_assoc] using h
  have diagonal:25*k+12≤37*E:=by omega
  have setupE:taylorSetupClock T n k r s B p≤30000000*E:=by
    simpa only [E,mul_assoc] using setup
  have taylorE:((T+1)*((T+1)*(6561*k*ticketRowRate k B (r*s)+10*k)+
      k*(99*Nat.clog 2 (B+1)+252)+9)+1)≤4000000*E:=by
    simpa only [E,mul_assoc] using taylor
  calc
    completeAtlasClock T n k r s B p≤50000000*E:=by
      unfold completeAtlasClock
      nlinarith only [setupE,taylorE,near,nearScale,diagonal]
    _ = _:=by dsimp only [E];ring
#print axioms feature_level_clock_envelope
#print axioms product_level_clock_envelope
#print axioms ticket_row_clock_envelope
#print axioms setup_taylor_clock_envelope
#print axioms whole_taylor_clock_envelope
#print axioms near_atlas_clock_envelope
#print axioms complete_atlas_clock_envelope
end NLARootBatch.MomentGeometry
end
