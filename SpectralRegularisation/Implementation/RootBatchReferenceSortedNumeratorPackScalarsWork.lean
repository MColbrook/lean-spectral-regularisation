module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedPackedNumeratorArgsWork
public import SpectralRegularisation.Implementation.RootBatchTriangleScalarFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
  NLARootBatch.Packed NLARootBatch.TriangularPreparation

def rawNumeratorPackingArgs (left : Bool) := sequenceProgram (program (bindPackedNumerator left)) installTriangleScalars

/-- Derive the packer's real arithmetic constants from the actual group
bit word. This numerator packer does not consume a squared radix place, so
the scalar installer receives exponent zero. -/
theorem raw_numerator_packing_args (left : Bool) (s : MachineState) (pc : s.pc=0) (b : ℕ)
    (bits : s.indices 132702=b) :
    ∃ a, execute (rawNumeratorPackingArgs left) (9*b+55) s=some a ∧ Halted (rawNumeratorPackingArgs left) a ∧
      a.indices 0=s.indices 133022 ∧ a.indices 1=s.indices (rowWidthPort left) ∧
      a.indices 15=s.indices 181230 ∧ a.indices 132751=s.indices 181231 ∧ a.indices 31=s.indices 31 ∧
      a.indices 132702=26*b ∧ a.registers 132730=groupMesh b ∧
      a.registers 132731=(groupMantissa b:ℝ) ∧ a.registers 132732=((2^(26*b):ℕ):ℝ) ∧
      a.memory=s.memory := by
  obtain ⟨h,prep,hp,rows,width,src,node,zero,mem,_,ports⟩:=prepare_packed_numerator left s pc
  let c:MachineState:={h with pc:=0}
  have raw : c.indices 132702=b:=(ports _ (by decide)).trans bits
  obtain ⟨f,ex,hf,encoded,mesh,shift,radix,_,fm,low,_,_,_⟩:=install_triangle_scalars c rfl b 0 raw zero
  have run:=execute_sequence _ _ _ _ _ _ _ prep hp ex
  refine ⟨_,by simpa only [rawNumeratorPackingArgs,Nat.mul_zero,Nat.add_zero,show 6+1+(9*b+48)=9*b+55 by omega] using run,
    halted_sequence _ _ _ hf,(low 0 (by decide) (by decide)).trans rows,(low 1 (by decide) (by decide)).trans width,
    (low 15 (by decide) (by decide)).trans src,(low 132751 (by decide) (by decide)).trans node,
    (low 31 (by decide) (by decide)).trans (ports _ (by decide)),encoded,mesh,shift,radix,fm.trans mem⟩
end NLARootBatch.ReferenceTransport
end
