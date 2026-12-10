module

public import SpectralRegularisation.Implementation.RootBatchReferenceOrientedAtlasEntryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAPolynomialDegree
def columnAtlasEntry(side:Bool):=IndexTest.code 191628 191621 (orientedAtlasEntry side) zeroAtlasEntry
def maskedAtlasEntry(side:Bool):=IndexTest.code 191628 191620 (columnAtlasEntry side) zeroAtlasEntry
theorem column_atlas_entry (side:Bool)(a:MachineState)(pc:a.pc=0)(zero:a.indices 191628=0):
  ∃ t f,execute (columnAtlasEntry side) t a=some f ∧ Halted (columnAtlasEntry side) f ∧ t≤16 ∧
    readComplex f.memory (a.indices 191626) 0=(if 0<a.indices 191621 then orientedAtlasValue side a else 0) ∧ AtlasFrame a f:=by
  let b:MachineState:={a with pc:=0}
  by_cases active:0<a.indices 191621
  · obtain ⟨f,go,hf,out,frame⟩:=oriented_atlas_entry side b rfl
    obtain ⟨run,halt⟩:=IndexTest.take_true 191628 191621 _ zeroAtlasEntry a f 15 pc (zero.symm ▸ active) go hf
    refine ⟨_,_,run,halt,by decide,?_,⟨frame.memory,frame.ix,frame.reals⟩⟩
    rw [if_pos active];exact out
  · obtain ⟨f,go,hf,out,frame⟩:=zero_atlas_entry b rfl
    obtain ⟨run,halt⟩:=IndexTest.take_false 191628 191621 (orientedAtlasEntry side) _ a f 5 pc (by omega) go hf
    refine ⟨_,_,run,halt,by decide,?_,⟨frame.memory,frame.ix,frame.reals⟩⟩
    rw [if_neg active];exact out

theorem masked_atlas_entry(side:Bool)(a:MachineState)(pc:a.pc=0)(zero:a.indices 191628=0):
  ∃ t f,execute (maskedAtlasEntry side) t a=some f ∧ Halted (maskedAtlasEntry side) f ∧ t≤17 ∧
    readComplex f.memory (a.indices 191626) 0=(if 0<a.indices 191620 ∧ 0<a.indices 191621 then orientedAtlasValue side a else 0) ∧ AtlasFrame a f:=by
  let b:MachineState:={a with pc:=0}
  by_cases active:0<a.indices 191620
  · obtain ⟨t,f,go,hf,fee,out,frame⟩:=column_atlas_entry side b rfl zero
    obtain ⟨run,halt⟩:=IndexTest.take_true 191628 191620 _ zeroAtlasEntry a f t pc (zero.symm ▸ active) go hf
    refine ⟨_,_,run,halt,by omega,?_,⟨frame.memory,frame.ix,frame.reals⟩⟩
    simpa only [b,relocateState,orientedAtlasValue,localAtlasAddress,active,true_and] using out
  · obtain ⟨f,go,hf,out,frame⟩:=zero_atlas_entry b rfl
    obtain ⟨run,halt⟩:=IndexTest.take_false 191628 191620 (columnAtlasEntry side) _ a f 5 pc (by omega) go hf
    refine ⟨_,_,run,halt,by decide,?_,⟨frame.memory,frame.ix,frame.reals⟩⟩
    rw [if_neg (fun h=>active h.1)];exact out
end NLARootBatch.MomentGeometry
end
