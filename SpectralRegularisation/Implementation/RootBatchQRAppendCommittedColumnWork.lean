module

public import SpectralRegularisation.Implementation.RootBatchQRMatchedBankWork
public import SpectralRegularisation.Implementation.RootBatchQRRealDenseInputsWork
public import SpectralRegularisation.Implementation.RootBatchQRDenseAboveBankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLARootMixedQR

theorem append_committed_q_column {N j b B : ℕ} (a : MachineState) (pc : a.pc=0)
    {Q : Matrix (Fin N) (Fin j) ℂ} {A : Matrix (Fin N) (Fin (j+1)) ℂ} {R : Matrix (Fin (j+1)) (Fin (j+1)) ℂ}
    (old : MatchedQRBank a b Q) (factor : DenseFactors A R a) (unit : UnitColumns A)
    (kept : ∀ i (k : Fin j),A i k.castSucc=Q i k) (place : QRPlanePlacement a N B)
    (order : B+8*N≤a.indices 178110) :
    ∃ t f,execute qrReplayColumn t a=some f ∧ Halted qrReplayColumn f ∧ t≤qrReplayCost N b ∧
      MatchedQRBank f b A ∧ DenseFactors A R f ∧ QRPlanePlacement f N B ∧
      f.indices 31=a.indices 31+2*N ∧ (∀ x,x<a.indices 31 → (x<B ∨ B+8*N≤x) → f.memory x=a.memory x) ∧
      f.indices 178110=a.indices 178110 ∧ f.indices 178111=a.indices 178111 ∧ f.indices 178103=a.indices 178103 ∧
      ∀ k,178162≤k → f.indices k=a.indices k:=by
  obtain ⟨mat,tables,oldp,olda⟩:=old
  obtain ⟨inputs,newp,newa⟩:=qr_inputs_of_dense_factors factor unit order
  have bank:=qr_rebind_extended_column tables oldp olda kept newp newa
  have lo : B+8*N≤qrDenseColumnBase a N j:=by unfold qrDenseColumnBase;omega
  have lt : j<j+1:=Nat.lt_succ_self _
  obtain ⟨t,f,run,hh,time,rank,both,loc,top,mem,qp,bt,rp,ix,_⟩:=qr_replay_column a pc (qrDensePlanes a N)
    bank place factor.size lo (inputs.span j lt) (inputs.source j lt) inputs.bounded
  have dense:=qr_dense_above_bank factor order qp rp (by omega) mem
  exact ⟨t,f,run,hh,time,⟨qrDensePlanes a N,both,newp,newa⟩,dense,loc,top,mem,qp,rp,bt,ix⟩
end NLARootBatch.Packed
end
