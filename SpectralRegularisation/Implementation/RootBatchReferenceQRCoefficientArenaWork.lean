module

public import SpectralRegularisation.Implementation.RootBatchQRCoefficientProductWork
public import SpectralRegularisation.Implementation.RootBatchQROperatorCallWork
public import SpectralRegularisation.Implementation.RootBatchQRRouteFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
open scoped Matrix.Norms.L2Operator

theorem qr_coefficient_product_with_arena {N j b : ℕ} (a : MachineState) (pc : a.pc=0) (mat : Bool→ℕ→ℕ→ℝ)
    (A : Matrix (Fin j) (Fin N) ℂ) (entries : ∀ i k,groupEntry mat i.val k.val=A i k)
    (stored : QRTableSource a true N j b mat) (span : a.indices 178120+2*N≤a.indices 31)
    (amp : ‖qrWords a (a.indices 178120) N‖≤256) :
    ∃ t f,execute qrCoefficientProduct t a=some f ∧ Halted qrCoefficientProduct f ∧ t≤13000*(N+1)*(b+1)+3 ∧ f.indices 31=a.indices 31+4*(N+j)+2*j ∧
      f.indices 178150=a.indices 178120 ∧ f.indices 31=f.indices 178121+2*j ∧
      ‖qrWords f (f.indices 178121) j-qrMatVec A (qrWords a (a.indices 178120) N)‖≤(groupScale b)⁻¹^20 ∧
      QRTableFrame a f ∧ (∀ k,178153≤k → f.indices k=a.indices k):=by
  obtain ⟨start,hh,_⟩:=program_correct (qrRoute true) a pc
  let c:=qrRouteState (qrRoute true) a
  have framed:=qr_route_frame a true
  have fr : QRTableFrame a c:=framed
  obtain ⟨saved,inp,front,high⟩:=route_before a
  have ptr : c.indices 178120=a.indices 178120:=inp
  have wp : qrWords c (c.indices 178120) N=qrWords a (a.indices 178120) N:=by rw [ptr];exact qr_route_words _ _ _ _
  have range : c.indices 178120+2*N≤c.indices 31:=by change _≤(run (qrRoute true) a).indices 31;rw [ptr,front];exact span
  obtain ⟨t,f,ex,stop,ct,out,space,err,frame,ix⟩:=qr_product_operator c rfl true mat A entries (stored.transport fr) range (by change ‖qrWords c (c.indices 178120) N‖≤256;rw [wp];exact amp)
  have original : f.indices 178150=a.indices 178120:=(ix _ (by decide) (by decide)).trans saved
  change ‖qrWords f (f.indices 178121) j-qrMatVec A (qrWords c (c.indices 178120) N)‖≤_ at err
  rw [wp] at err
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ start hh ex,halted_sequence _ _ _ stop,?_,?_,original,space,err,⟨(fr.trans frame).frontier,(fr.trans frame).oldmem,(fr.trans frame).indices,(fr.trans frame).reals⟩,?_⟩
  · change 2+1+t≤_;omega
  · change f.indices 31=_
    change f.indices 178121=c.indices 31+4*(N+j) at out
    change c.indices 31=a.indices 31 at front
    rw [space,out,front] <;> simp
  · intro k hk;exact (ix _ (by omega) (by omega)).trans (high k (by omega) (by omega))
end NLARootBatch.Packed
end
