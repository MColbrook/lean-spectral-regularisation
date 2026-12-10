module

public import SpectralRegularisation.Implementation.RootBatchQRSignPrecisionFieldsWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPowerFrameWork
public import SpectralRegularisation.Implementation.RootBatchQRSignMatrixEntriesWork
public import SpectralRegularisation.Implementation.RootBatchMatrixPlaneSetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARealRegisterFrames NLANaturalIndexCode

def signOperandBase (side : Bool):ℚ:=if side then 1 else 2
def signBitCount : List Assignment:=[.literal 179040 26,.mul 132702 179040 178103]
def signSetConstants (side : Bool):=sequenceProgram signPrecisionFields
  (sequenceProgram (qrParameterPower (.inl (signOperandBase side)) 178103 179030) (program signBitCount))

theorem sign_constants (a : MachineState) (pc : a.pc=0) (side : Bool) (b : ℕ) (bits : a.indices 178103=b) :
    ∃ f,execute (signSetConstants side) (12*b+46) a=some f ∧ Halted (signSetConstants side) f ∧
      f.indices 132702=26*b ∧ f.registers 132730=groupMesh b ∧ f.registers 132731=(groupMantissa b:ℝ) ∧
      f.registers 132732=((2^(26*b):ℕ):ℝ) ∧ f.registers 179030=signMatrixScale b side ∧ f.memory=a.memory ∧
      f.indices 31=a.indices 31 ∧ (∀ k,179000≤k → k≠179040 → f.indices k=a.indices k):=by
  obtain ⟨g,go,hg,mesh,shift,radix,mem,idx,rg⟩:=sign_precision_fields a pc b bits
  let c:={g with pc:=0}
  have hi : ∀ k,179000≤k → c.indices k=a.indices k:=by
    apply execute_keeps_large_indices _ _ _ _ _ _ go;unfold programIndexWritesBelow;decide +kernel
  obtain ⟨h,ex,hh,p,hm,ix,re⟩:=sign_parameter_power_frame c rfl (.inl (signOperandBase side)) 178103 179030 (by decide)
  have cb : c.indices 178103=b:=(idx _ (by decide)).trans bits
  let d:={h with pc:=0}
  obtain ⟨prep,hp,_⟩:=NLANaturalIndexCode.program_correct signBitCount d rfl
  have mid:=execute_sequence _ _ _ _ _ _ _ ex hh prep
  have all:=execute_sequence _ _ _ _ _ _ _ go hg mid
  rw [cb] at all
  have clock : 9*b+32+1+(3*b+10+1+signBitCount.length)=12*b+46:=by change _+(3*b+10+1+2)=_;omega
  rw [clock] at all
  have hb : d.indices 178103=b:=(ix _ (by decide)).trans cb
  have regs : (run signBitCount d).registers=h.registers:=run_reals _ _
  have dm : d.memory=a.memory:=hm.trans mem
  refine ⟨_,all,halted_sequence _ _ _ (halted_sequence _ _ _ hp),?_,?_,?_,?_,?_,(run_memory signBitCount d).trans dm,?_,?_⟩
  · change (run signBitCount d).indices 132702=_;simp [signBitCount,run,applyAssignment,value,destination,hb]
  · change (run signBitCount d).registers 132730=_;rw [regs];exact (re _ (by decide) (by decide)).trans mesh
  · change (run signBitCount d).registers 132731=_;rw [regs];exact (re _ (by decide) (by decide)).trans shift
  · change (run signBitCount d).registers 132732=_;rw [regs];exact (re _ (by decide) (by decide)).trans radix
  · change (run signBitCount d).registers 179030=_;rw [regs,p,cb];cases side <;> simp [qrBaseValue,signOperandBase,signMatrixScale,groupScale]
  · change (run signBitCount d).indices 31=_;have e : d.indices 31=a.indices 31:=(ix _ (by decide)).trans (idx _ (by decide));simp [signBitCount,run,applyAssignment,destination,e]
  · intro k hk ne;change (run signBitCount d).indices k=_
    have d0 : d.indices k=a.indices k:=(ix _ (by omega)).trans (hi k hk)
    simp [signBitCount,run,applyAssignment,destination,Function.update_of_ne ne,Function.update_of_ne (show k≠132702 by omega),d0]
end NLARootBatch.Packed
end
