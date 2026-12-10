module

public import SpectralRegularisation.Implementation.RootBatchQRInitialPrecisionFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def qrSeedRank : Program:=[.indexLiteral 178101 0 1,.indexLiteral 178098 208 2,.indexMul 178102 178098 178103 3,.literal 178144 1 4,.halt]
def qrSeeded (a : MachineState):MachineState:=
  {a with
    pc:=4
    indices:=Function.update (Function.update (Function.update a.indices 178101 0) 178098 208) 178102 (208*a.indices 178103)
    registers:=Function.update a.registers 178144 1}
def qrStartBucket:=sequenceProgram qrPrecisionFields (sequenceProgram (qrParameterPower (.inr 178102) 178100 178134) qrSeedRank)
theorem start_qr_bucket (a : MachineState) (pc : a.pc=0) (N b : ℕ) (dim : a.indices 178100=N) (bits : a.indices 178103=b) :
    ∃ f,execute qrStartBucket (9*b+3*N+48) a=some f ∧ Halted qrStartBucket f ∧ f.memory=a.memory ∧
      f.indices 178101=0 ∧ f.indices 178102=26*(8*b) ∧ f.registers 178144=1 ∧ f.registers 178100=groupMesh (8*b) ∧
      f.registers 178101=(groupMantissa (8*b):ℝ) ∧ f.registers 178102=((2^(26*(8*b)):ℕ):ℝ) ∧
      f.registers 178134=((2^(26*(8*b)):ℕ):ℝ)^N ∧
      (∀ k,k<178210 → k≠178098 → k≠178101 → k≠178102 → f.indices k=a.indices k):=by
  obtain ⟨g,go,hh,mesh,shift,radix,gm,ix,re⟩:=qr_precision_fields a pc b bits
  let c:={g with pc:=0}
  have n : c.indices 178100=N:=(ix _ (by decide)).trans dim
  obtain ⟨h,pp,hp,pow,hm,ix2,re2⟩:=qr_parameter_power c rfl (.inr 178102) 178100 178134 (by decide)
  let d:={h with pc:=0}
  have ex : execute qrSeedRank 4 d=some (qrSeeded d):=by simp [execute,step,qrSeedRank,qrSeeded,d]
  have hz : Halted qrSeedRank (qrSeeded d):=rfl
  have bi : d.indices 178103=b:=(ix2 _ (by decide)).trans ((ix _ (by decide)).trans bits)
  have rdx : qrBaseValue (.inr 178102) c=g.registers 178102:=rfl
  rw [rdx,radix,n] at pow
  have trace:=execute_sequence _ _ _ _ _ _ _ go hh (execute_sequence _ _ _ _ _ _ _ pp hp ex)
  rw [n,show 9*b+32+1+(3*N+10+1+4)=9*b+3*N+48 by omega] at trace
  refine ⟨_,trace,halted_sequence _ _ _ (halted_sequence _ _ _ hz),hm.trans gm,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (qrSeeded d).indices 178101=0;simp [qrSeeded]
  · change (qrSeeded d).indices 178102=26*(8*b);simp [qrSeeded,bi];omega
  · change (qrSeeded d).registers 178144=1;simp [qrSeeded]
  · exact (re2 _ (by decide) (by decide)).trans mesh
  · exact (re2 _ (by decide) (by decide)).trans shift
  · exact (re2 _ (by decide) (by decide)).trans radix
  · exact pow
  · intro k hk u v w
    change (qrSeeded d).indices k=_
    simp only [qrSeeded,Function.update_of_ne u,Function.update_of_ne v,Function.update_of_ne w]
    exact (ix2 k hk).trans (ix k hk)
end NLARootBatch.Packed
end
