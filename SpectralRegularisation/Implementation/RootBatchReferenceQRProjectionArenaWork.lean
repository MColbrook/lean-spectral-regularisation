module

public import SpectralRegularisation.Implementation.RootBatchQRProjectionProductWork
public import SpectralRegularisation.Implementation.RootBatchQROperatorCallWork
public import SpectralRegularisation.Implementation.RootBatchQRRouteFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode

theorem qr_projection_product_with_arena {N j b : ℕ} (a : MachineState) (pc : a.pc=0) (mat : Bool→ℕ→ℕ→ℝ)
    (A : Matrix (Fin N) (Fin j) ℂ) (entries : ∀ i k,groupEntry mat i.val k.val=A i k)
    (stored : QRTableSource a false N j b mat) (span : a.indices 178121+2*j≤a.indices 31)
    (amp : ‖qrWords a (a.indices 178121) j‖≤256) :
    ∃ t f,execute qrProjectionProduct t a=some f ∧ Halted qrProjectionProduct f ∧ t≤13000*(N+1)*(b+1)+4 ∧ f.indices 31=a.indices 31+4*(j+N)+2*N ∧
      f.indices 178150=a.indices 178150 ∧ f.indices 178151=a.indices 178121 ∧ f.indices 31=f.indices 178121+2*N ∧
      ‖qrWords f (f.indices 178121) N-qrMatVec A (qrWords a (a.indices 178121) j)‖≤(groupScale b)⁻¹^20 ∧
      QRTableFrame a f ∧ (∀ k,178153≤k → f.indices k=a.indices k):=by
  obtain ⟨start,hh,_⟩:=program_correct (qrRoute false) a pc
  let c:=qrRouteState (qrRoute false) a
  have fr : QRTableFrame a c:=qr_route_frame a false
  obtain ⟨saved,inp,front,high⟩:=route_between a
  have ptr : c.indices 178120=a.indices 178121:=inp
  have wp : qrWords c (c.indices 178120) j=qrWords a (a.indices 178121) j:=by rw [ptr];exact qr_route_words _ _ _ _
  have range : c.indices 178120+2*j≤c.indices 31:=by change _≤(run (qrRoute false) a).indices 31;rw [ptr,front];exact span
  obtain ⟨t,f,ex,stop,ct,out,space,err,frame,ix⟩:=qr_product_operator c rfl false mat A entries (stored.transport fr) range (by change ‖qrWords c (c.indices 178120) j‖≤256;rw [wp];exact amp)
  have xptr : f.indices 178150=a.indices 178150:=(ix _ (by decide) (by decide)).trans (high 178150 (by decide) (by decide) (by decide))
  have aptr : f.indices 178151=a.indices 178121:=(ix _ (by decide) (by decide)).trans saved
  change ‖qrWords f (f.indices 178121) N-qrMatVec A (qrWords c (c.indices 178120) j)‖≤_ at err
  rw [wp] at err
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ start hh ex,halted_sequence _ _ _ stop,?_,?_,xptr,aptr,space,err,⟨(fr.trans frame).frontier,(fr.trans frame).oldmem,(fr.trans frame).indices,(fr.trans frame).reals⟩,?_⟩
  · change 3+1+t≤_;omega
  · change f.indices 31=_
    change f.indices 178121=c.indices 31+4*(j+N) at out
    change c.indices 31=a.indices 31 at front
    rw [space,out,front] <;> simp
  · intro k hk;exact (ix _ (by omega) (by omega)).trans (high k (by omega) (by omega) (by omega))
end NLARootBatch.Packed
end
