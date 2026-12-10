module

public import SpectralRegularisation.Implementation.RootAssemblyQFinalBitsWork
public import SpectralRegularisation.Implementation.RootAssemblyQRowMajorWork
public import SpectralRegularisation.Implementation.RootBatchTriangleScalarFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.FinalQ
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Packed
  NLARootBatch.TriangularPreparation NLAToomStridedGather

def prepareSquareInput (left : Bool) := sequenceProgram (copyDenseQRowMajor left) (sequenceProgram installFinalBits installTriangleScalars)

structure SquareInput (raw : ℕ→ℕ→ℂ) (n b : ℕ) (f : MachineState) : Prop where
  rows : f.indices 132852=n
  cols : f.indices 132853=n
  bits : f.indices 132702=26*b
  mesh : f.registers 132730=groupMesh b
  limit : f.registers 132731=(groupMantissa b:ℝ)
  radix : f.registers 132732=((2^(26*b):ℕ):ℝ)
  place : f.registers 132817=((2^(26*b):ℕ):ℝ)^n
  span : f.indices 132854+2*(n*n)≤f.indices 31
  read : ∀ i<n,∀ j<n,NLAPolynomialDegree.readComplex f.memory (f.indices 132854) (i*n+j)=raw i j

theorem prepare_square_input (left : Bool) (a : MachineState) (pc : a.pc=0) (n : ℕ)
    (dim : a.indices 180000=n) (live : a.indices (qPort left)+2*(n*n)≤a.indices 31) :
    ∃ t f,execute (prepareSquareInput left) t a=some f ∧ Halted (prepareSquareInput left) f ∧
      SquareInput (fun i j=>complexWord a.memory (a.indices (qPort left)) (j*n+i)) n (finalBits n) f ∧
      f.indices 31=a.indices 31+2*n+2*(n*n) ∧ (∀ z,z<a.indices 31 → f.memory z=a.memory z) ∧
      t≤64*(n+1)^2+3*Nat.clog 2 (2*n)+9*finalBits n+3*n+66 := by
  obtain ⟨v,g,eg,hg,_,src,top,words,old,ix,_,price⟩:=dense_q_to_row_major left a pc n dim live
  let c:MachineState:={g with pc:=0}
  have cd:c.indices 180000=n:=(ix _ (by decide) (by decide) (by decide)).trans dim
  obtain ⟨h,eh,hh,bit,rows,cols,height,atSrc,front,mem,_,_⟩:=install_final_bits c rfl n cd
  let z:MachineState:={h with pc:=0}
  obtain ⟨w,ew,hw,bits,mesh,lim,rad,place,memory,I,_,_,_⟩:=install_triangle_scalars z rfl (finalBits n) n bit height
  have rwRows : w.indices 132852=n := (I _ (by decide) (by decide +kernel)).trans rows
  have rwCols : w.indices 132853=n := (I _ (by decide) (by decide +kernel)).trans cols
  have addr : w.indices 132854=g.indices 133023 := (I _ (by decide) (by decide +kernel)).trans atSrc
  have heap : w.indices 31=g.indices 31 := (I _ (by decide) (by decide +kernel)).trans front
  have saved : w.memory=g.memory:=memory.trans mem
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ eg hg (execute_sequence _ _ _ _ _ _ _ eh hh ew),
    halted_sequence _ _ _ (halted_sequence _ _ _ hw),⟨rwRows,rwCols,bits,mesh,lim,rad,place,?_,?_⟩,heap.trans top,?_,?_⟩
  · change w.indices 132854+2*(n*n)≤w.indices 31
    rw [addr,src,heap,top]
  · intro i hi j hj
    change NLAPolynomialDegree.readComplex w.memory (w.indices 132854) (i*n+j)=_
    rw [addr,saved];exact words i hi j hj
  · intro y hy;exact (congrFun saved y).trans (old y hy)
  · change v+1+(3*Nat.clog 2 (2*n)+16+1+(9*finalBits n+3*n+48))≤_
    omega

end NLARootBatch.FinalQ
end
