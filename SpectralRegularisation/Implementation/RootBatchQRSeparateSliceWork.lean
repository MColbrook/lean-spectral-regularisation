module

public import SpectralRegularisation.Implementation.RootBatchQRPlaneSlotsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation
theorem outside_next_plane {a : MachineState} {N B : ℕ} (p : QRPlanePlacement a N B) (cur other : Bool×Bool) (ex : Bool)
    (distinct : other≠cur) {i j : ℕ} (hi : i<N) (hj : j<N) :
    let x:=a.indices (qrSlicePort other.1 other.2 ex)+i
    x<a.indices 31 ∧ x≠a.indices (qrExtra cur.1 cur.2)+j ∧ (x<a.indices (qrActive cur.1 cur.2) ∨ a.indices (qrActive cur.1 cur.2)+N≤x):=by
  intro x
  have neq (b : Bool) : ¬(other.1=cur.1 ∧ other.2=cur.2 ∧ ex=b):=by
    rintro ⟨h,k,_⟩;exact distinct (Prod.ext h k)
  have ax:=p.apart (neq true);have bx:=p.apart (neq false)
  change _+N≤a.indices (qrExtra cur.1 cur.2) ∨ a.indices (qrExtra cur.1 cur.2)+N≤_ at ax
  change _+N≤a.indices (qrActive cur.1 cur.2) ∨ a.indices (qrActive cur.1 cur.2)+N≤_ at bx
  have span:=(p.span other.1 other.2 ex).trans p.room
  dsimp only [x];constructor
  · omega
  constructor <;> omega
theorem outside_all_planes {a : MachineState} {N B : ℕ} (p : QRPlanePlacement a N B) (cur : Bool×Bool) {x j : ℕ}
    (outside : x<B ∨ B+8*N≤x) (hj : j<N) :
    x≠a.indices (qrExtra cur.1 cur.2)+j ∧ (x<a.indices (qrActive cur.1 cur.2) ∨ a.indices (qrActive cur.1 cur.2)+N≤x):=by
  have ax:=p.span cur.1 cur.2 true;have bx:=p.span cur.1 cur.2 false
  have al:=p.pointers cur.1 cur.2 true;have bl:=p.pointers cur.1 cur.2 false
  change a.indices (qrExtra cur.1 cur.2)+N≤_ at ax
  change a.indices (qrActive cur.1 cur.2)+N≤_ at bx
  change a.indices (qrExtra cur.1 cur.2)=_ at al
  change a.indices (qrActive cur.1 cur.2)=_ at bl
  constructor <;> omega
end NLARootBatch.Packed
end
