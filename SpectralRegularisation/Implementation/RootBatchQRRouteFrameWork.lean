module

public import SpectralRegularisation.Implementation.RootBatchQRPassRoutesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
def qrRouteState (xs : List Assignment) (a : MachineState) : MachineState:={run xs a with pc:=0}
theorem qr_route_frame (a : MachineState) (first : Bool) : QRTableFrame a (qrRouteState (qrRoute first) a):=by
  cases first
  · obtain ⟨_,_,front,ix⟩:=route_between a
    exact ⟨front.ge,fun x _=>congrFun (run_memory (qrRoute false) a) x,
      fun k h l n1 _=>ix k n1 (by omega) (by omega),fun k _=>congrFun (run_reals (qrRoute false) a) k⟩
  · obtain ⟨_,_,front,ix⟩:=route_before a
    exact ⟨front.ge,fun x _=>congrFun (run_memory (qrRoute true) a) x,
      fun k h l _ _=>ix k (by omega) (by omega),fun k _=>congrFun (run_reals (qrRoute true) a) k⟩
theorem qr_residual_frame (a : MachineState):QRTableFrame a (qrRouteState qrResidualArgs a):=by
  obtain ⟨_,_,_,_,front,ix⟩:=route_residual a
  exact ⟨front.ge,fun x _=>congrFun (run_memory qrResidualArgs a) x,
    fun k h l _ _=>ix k h (by omega),fun k _=>congrFun (run_reals qrResidualArgs a) k⟩
theorem qr_route_words (xs : List Assignment) (a : MachineState) (ptr n : ℕ) :
    qrWords (qrRouteState xs a) ptr n=qrWords a ptr n:=by
  ext i
  change NLANodewiseQuotient.complexWord (run xs a).memory _=_
  rw [run_memory];rfl
end NLARootBatch.Packed
end
