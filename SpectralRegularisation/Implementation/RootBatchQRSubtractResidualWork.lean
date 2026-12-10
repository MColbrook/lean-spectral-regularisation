module

public import SpectralRegularisation.Implementation.RootBatchQRRouteFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
def qrSubtractResidual:=sequenceProgram (program qrResidualArgs) (qrLinear false)
theorem qr_subtract_residual (a : MachineState) (pc : a.pc=0) (N : ℕ) (dim : a.indices 178100=N)
    (spanX : a.indices 178150+2*N≤a.indices 31) (spanY : a.indices 178121+2*N≤a.indices 31) :
    ∃ t f,execute qrSubtractResidual t a=some f ∧ Halted qrSubtractResidual f ∧ t≤18*N+21 ∧
      f.indices 178152=a.indices 31 ∧ f.indices 31=f.indices 178152+2*N ∧
      qrWords f (f.indices 178152) N=qrWords a (a.indices 178150) N-qrWords a (a.indices 178121) N ∧
      QRTableFrame a f ∧ f.indices 178151=a.indices 178151 ∧ ∀ k,178153≤k → f.indices k=a.indices k:=by
  obtain ⟨start,hh,_⟩:=program_correct qrResidualArgs a pc
  let c:=qrRouteState qrResidualArgs a
  have cf : QRTableFrame a c:=qr_residual_frame a
  obtain ⟨n,l,r,o,cap,high⟩:=route_residual a
  have d : c.indices 178090=N:=n.trans dim
  have p : c.indices 178091=a.indices 178150:=l
  have q : c.indices 178092=a.indices 178121:=r
  have top : c.indices 31=a.indices 31:=cap
  obtain ⟨t,f,ex,stop,ct,val,front,kept,ix,re⟩:=qr_linear false c rfl N d (by rw [p,top];exact spanX) (by rw [q,top];exact spanY)
  have fp : f.indices 178152=a.indices 31:=(ix _ (by decide)).trans o
  have y : f.indices 31=f.indices 178152+2*N:=by rw [front,fp,top]
  have fr : QRTableFrame c f:=⟨by rw [front];omega,kept,fun k hi _ _ _=>ix k hi,fun k hi=>re k (by omega)⟩
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ start hh ex,halted_sequence _ _ _ stop,?_,fp,y,?_,⟨(cf.trans fr).frontier,(cf.trans fr).oldmem,(cf.trans fr).indices,(cf.trans fr).reals⟩,
    (ix _ (by decide)).trans (high 178151 (by decide) (by decide)),fun k hk=>(ix _ (by omega)).trans (high k (by omega) (by omega))⟩
  · change 5+1+t≤_;omega
  · change qrWords f (f.indices 178152) N=_
    rw [fp,←top]
    have m1 : qrWords c (a.indices 178150) N=qrWords a (a.indices 178150) N:=qr_route_words _ _ _ _
    have m2 : qrWords c (a.indices 178121) N=qrWords a (a.indices 178121) N:=qr_route_words _ _ _ _
    simpa only [Bool.false_eq_true,↓reduceIte,p,q,m1,m2] using val
end NLARootBatch.Packed
end
