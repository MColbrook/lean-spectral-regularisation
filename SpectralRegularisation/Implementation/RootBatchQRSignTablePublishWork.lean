module

public import SpectralRegularisation.Implementation.RootBatchQRRectangularSignComponentWork
public import SpectralRegularisation.Implementation.RootBatchQRSignCoordinatePrepackWork
public import SpectralRegularisation.Implementation.RootBatchQRParameterPowerWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
def signPublishIndexes : List Assignment:=[.literal 179080 0,.add 179000 132853 179080,.add 179001 132852 179080,
  .add 179002 132702 179080,.add 179003 132870 179080,.add 179004 132871 179080,.add 179005 132872 179080,
  .add 179006 132873 179080,.add 179009 31 179080]
def signPublishReals : Program:=[.copy 179000 132731 1,.copy 179001 132732 2,.mul 179003 179030 132730 3,.halt]
def signPublishedReals (a : MachineState):MachineState:=
  {a with
    pc:=3
    registers:=Function.update (Function.update (Function.update a.registers 179000 (a.registers 132731)) 179001 (a.registers 132732))
      179003 (a.registers 179030*a.registers 132730)}
def signPublish :=sequenceProgram (program signPublishIndexes) signPublishReals

theorem publish_sign_table (a : MachineState) (pc : a.pc=0) (side : Bool) (n m b : ℕ) (z : ℕ→ℕ→ℂ)
    (height : a.indices 132852=m) (wid : a.indices 132853=n) (kb : a.indices 132702=26*b)
    (sh : a.registers 132731=(groupMantissa b:ℝ)) (rd : a.registers 132732=((2^(26*b):ℕ):ℝ)) (mesh : a.registers 132730=groupMesh b)
    (sc : a.registers 179030=signMatrixScale b side) (power : a.registers 179002=((2^(26*b):ℕ):ℝ)^m)
    (budget : (2*n)^4≤2^b) (size : ∀ i<m,∀ j<n,‖z i j‖≤signMatrixScale b side)
    (tab : ∀ p,Resident (26*b) m n (groupMantissa b:ℤ) (fun i j=>signMatrixDigit b side (complexPlane p (z i j)))
      (a.indices (planeColumn p)) (a.indices (planeBias p)) a.memory)
    (live : ∀ p,a.indices (planeColumn p)+n≤a.indices 31 ∧ a.indices (planeBias p)+m≤a.indices 31) :
    ∃ f,execute signPublish 13 a=some f ∧ Halted signPublish f ∧ SignedCoordinateTable f side n m b z ∧
      f.memory=a.memory ∧ f.indices 179009=a.indices 31 ∧ f.indices 31=a.indices 31:=by
  obtain ⟨go,hh,_⟩:=NLANaturalIndexCode.program_correct signPublishIndexes a pc
  let c:={run signPublishIndexes a with pc:=0}
  have ex : execute signPublishReals 3 c=some (signPublishedReals c):=by simp [execute,step,signPublishReals,signPublishedReals,c]
  have h : Halted signPublishReals (signPublishedReals c):=rfl
  let f:=signPublishedReals c
  have ix : f.indices 179000=n ∧ f.indices 179001=m ∧ f.indices 179002=26*b ∧ f.indices 179009=a.indices 31 ∧ f.indices 31=a.indices 31:=by
    simp [f,c,signPublishedReals,signPublishIndexes,run,applyAssignment,destination,value,height,wid,kb]
  have cols (p : Bool) : f.indices (signGroupCols p)=a.indices (planeColumn p):=by
    cases p <;> simp [f,c,signPublishedReals,signPublishIndexes,run,applyAssignment,destination,value,signGroupCols,planeColumn]
  have bias (p : Bool) : f.indices (signGroupBias p)=a.indices (planeBias p):=by
    cases p <;> simp [f,c,signPublishedReals,signPublishIndexes,run,applyAssignment,destination,value,signGroupBias,planeBias]
  have regs : f.registers 179000=(groupMantissa b:ℝ) ∧ f.registers 179001=((2^(26*b):ℕ):ℝ) ∧
      f.registers 179002=((2^(26*b):ℕ):ℝ)^m ∧ f.registers 179003=signMatrixScale b side*groupMesh b:=by
    simp [f,c,signPublishedReals,signPublishIndexes,run,applyAssignment,sh,rd,power,sc,mesh]
  have mem : f.memory=a.memory:=run_memory _ _
  obtain ⟨n0,m0,b0,src,front⟩:=ix
  have built : SignedCoordinateTable f side n m b z:=by
    refine ⟨n0,m0,b0,regs.1,regs.2.1,regs.2.2.1,regs.2.2.2,budget,?_,?_,?_,?_⟩
    · intro p i hi j hj;cases p
      · exact (Complex.abs_re_le_norm _).trans (size i hi j hj)
      · exact (Complex.abs_im_le_norm _).trans (size i hi j hj)
    · intro p;rw [cols,src];exact (live p).1
    · intro p;rw [bias,src];exact (live p).2
    · intro p;rw [cols,bias,mem];exact tab p
  exact ⟨_,execute_sequence _ _ _ _ _ _ _ go hh ex,halted_sequence _ _ _ h,⟨built.dim,built.size,built.bits,built.shift,built.radix,built.place,built.mesh,built.budget,built.amplitude,built.cols,built.biases,built.resident⟩,mem,src,front⟩
end NLARootBatch.Packed
end
