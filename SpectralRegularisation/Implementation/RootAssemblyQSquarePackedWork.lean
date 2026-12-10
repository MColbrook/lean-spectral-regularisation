module

public import SpectralRegularisation.Implementation.RootAssemblyQSquareInputWork
public import SpectralRegularisation.Implementation.RootAssemblyRPlaneLocationsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace NLARootBatch.FinalQ
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Packed NLAToomStridedGather NLARealRegisterFrames
structure PackedSquare (raw : ℕ→ℕ→ℂ) (n b origin : ℕ) (f : MachineState) : Prop where
  rows : f.indices 132852=n
  cols : f.indices 132853=n
  bits : f.indices 132702=26*b
  mesh : f.registers 132730=groupMesh b
  limit : f.registers 132731=(groupMantissa b:ℝ)
  radix : f.registers 132732=((2^(26*b):ℕ):ℝ)
  place : f.registers 132817=((2^(26*b):ℕ):ℝ)^n
  address : PlaneLocations (origin+2*n+2*(n*n)) n n planeColumn planeBias f
  data : ∀ p,Resident (26*b) n n (groupMantissa b:ℤ) (fun i j=>meshInt (complexPlane p (raw i j)) (groupMesh b))
    (f.indices (planeColumn p)) (f.indices (planeBias p)) f.memory
  bounds : ∀ i<n,∀ j<n,‖raw i j‖≤1

def preparePackedQ (left : Bool) := sequenceProgram (prepareSquareInput left) buildBothPlanes

theorem pack_square_q (left : Bool) (a : MachineState) (pc : a.pc=0) (n : ℕ) (n1:1≤n)
    (dim : a.indices 180000=n) (live : a.indices (qPort left)+2*(n*n)≤a.indices 31)
    (bound:∀ i<n,∀ j<n,‖complexWord a.memory (a.indices (qPort left)) (j*n+i)‖≤1) :
    ∃ t f,execute (preparePackedQ left) t a=some f ∧ Halted (preparePackedQ left) f ∧
      PackedSquare (fun i j=>complexWord a.memory (a.indices (qPort left)) (j*n+i)) n (finalBits n) (a.indices 31) f ∧
      (∀ z,z<a.indices 31 → f.memory z=a.memory z) ∧
      t≤600*(n+1)^2*(finalBits n+1) := by
  obtain ⟨v,g,eg,hg,raw,top,old,price⟩:=prepare_square_input left a pc n dim live
  let c:MachineState:={g with pc:=0}
  obtain ⟨u,f,go,hh,time,_,res,_,keep,loc⟩:=pack_complex_matrix_locations c rfl n (finalBits n) n n _
    raw.rows raw.cols n1 (final_bits_budget n) raw.bits raw.mesh raw.limit raw.radix raw.span raw.read bound
  have saved (k:ℕ) (hc:programKeepsIndex buildBothPlanes k):f.indices k=g.indices k:=by
    change f.indices k=c.indices k
    exact execute_keeps_index _ _ _ _ _ hc go
  have reg(k:ℕ)(hi:132700≤k): f.registers k=g.registers k := by
    change f.registers k=c.registers k
    apply execute_keeps_large_reals _ 132700 _ _ _ _ go k hi
    unfold programRealWritesBelow;decide +kernel
  have hloc : PlaneLocations (a.indices 31+2*n+2*(n*n)) n n planeColumn planeBias f:=by
    change PlaneLocations (g.indices 31) _ _ _ _ _ at loc
    rwa [top] at loc
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ eg hg go,halted_sequence _ _ _ hh,⟨?_,?_,?_,(reg _ (by decide)).trans raw.mesh,
    (reg _ (by decide)).trans raw.limit,(reg _ (by decide)).trans raw.radix,(reg _ (by decide)).trans raw.place,⟨hloc.realBias,hloc.realColumn,hloc.imagBias,hloc.imagColumn,hloc.frontier⟩,res,bound⟩,?_,?_⟩
  · exact (saved _ (by unfold programKeepsIndex;decide +kernel)).trans raw.rows
  · exact (saved _ (by unfold programKeepsIndex;decide +kernel)).trans raw.cols
  · exact (saved _ (by unfold programKeepsIndex;decide +kernel)).trans raw.bits
  · intro z hz;exact (keep z (by change z<g.indices 31;rw [top];omega)).trans (old z hz)
  · change v+1+u≤_
    have key:Nat.clog 2 (2*n) ≤ finalBits n:=by unfold finalBits;omega
    nlinarith only [price,time,key,Nat.zero_le n,Nat.zero_le (finalBits n),Nat.zero_le (n*finalBits n),Nat.zero_le (n^2*finalBits n),Nat.zero_le (n^2)]
end NLARootBatch.FinalQ
end
