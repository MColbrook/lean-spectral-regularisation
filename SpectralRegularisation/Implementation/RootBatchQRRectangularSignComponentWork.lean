module

public import SpectralRegularisation.Implementation.RootBatchQRSignGroupSetupWork
public import SpectralRegularisation.Implementation.RootBatchMatrixPlaneSetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient

structure SignedCoordinateTable (a : MachineState) (side : Bool) (n m b : ℕ) (z : ℕ→ℕ→ℂ) : Prop where
  dim : a.indices 179000=n
  size : a.indices 179001=m
  bits : a.indices 179002=26*b
  shift : a.registers 179000=(groupMantissa b:ℝ)
  radix : a.registers 179001=((2^(26*b):ℕ):ℝ)
  place : a.registers 179002=((2^(26*b):ℕ):ℝ)^m
  mesh : a.registers 179003=signMatrixScale b side*groupMesh b
  budget : (2*n)^4≤2^b
  amplitude : ∀ p i,i<m → ∀ j,j<n → |complexPlane p (z i j)|≤signMatrixScale b side
  cols : ∀ p,a.indices (signGroupCols p)+n≤a.indices 179009
  biases : ∀ p,a.indices (signGroupBias p)+m≤a.indices 179009
  resident : ∀ p,Resident (26*b) m n (groupMantissa b:ℤ) (fun i j=>signMatrixDigit b side (complexPlane p (z i j)))
    (a.indices (signGroupCols p)) (a.indices (signGroupBias p)) a.memory

def referenceGroupComponent (imag : Bool):=sequenceProgram (signGroupSetup imag) signedQuery

theorem signed_coordinate_component {n m b : ℕ} (a : MachineState) (pc : a.pc=0) (side imag : Bool)
    (sig : MachineState) (raw nom : Bool→ℕ) (sg : SignBank n sig raw nom)
    (z : ℕ→ℕ→ℂ) (table : SignedCoordinateTable a side n m b z)
    (signs : ∀ j<n,a.memory (a.indices 179007+j)=sig.memory (raw side+j)) (scaled : a.memory (a.indices 179008)=sig.memory (nom side)) :
    ∃ t f,execute (referenceGroupComponent imag) t a=some f ∧ Halted (referenceGroupComponent imag) f ∧
      t≤11*n+m*(7*(26*b)+27)+29 ∧
      (∀ i<m,f.memory (signGroupOut a imag+i)=∑ j∈Finset.range n,signMatrixWord b side (complexPlane imag (z i j))*sig.memory (nom side+j)) ∧
      ∀ x,(x<signGroupOut a imag ∨ signGroupOut a imag+m≤x) → f.memory x=a.memory x:=by
  obtain ⟨g,ready,hr,shape⟩:=sign_group_setup a pc imag
  let c:=signGroupInput a imag
  obtain ⟨ni,ht,kb,zero,col,bias,rawp,nomp,out,sh,rd,pl,scale,mem⟩:=sign_group_keys a imag
  have le : a.indices 179009≤signGroupOut a imag:=by unfold signGroupOut;omega
  obtain ⟨u,f,run,hh,time,vals,old⟩:=sign_real_component_query c rfl side sig raw nom sg (fun i j=>complexPlane imag (z i j))
    table.budget (table.amplitude imag) (ni.trans table.dim) (ht.trans table.size) (kb.trans table.bits) zero
    (sh.trans table.shift) (rd.trans table.radix) (pl.trans table.place) (scale.trans table.mesh)
    (by rw [show c.indices 131001=_ from col,show c.indices 131013=_ from bias,show c.memory=_ from mem];exact table.resident imag)
    (by rw [show c.indices 131001=_ from col,show c.indices 131014=_ from out];exact (table.cols imag).trans le)
    (by rw [show c.indices 131013=_ from bias,show c.indices 131014=_ from out];exact (table.biases imag).trans le)
    (by intro j hj;rw [show c.memory=_ from mem,show c.indices 131002=_ from rawp];exact signs j hj)
    (by rw [show c.memory=_ from mem,show c.indices 131023=_ from nomp];exact scaled)
  change {g with pc:=0}=c at shape
  rw [←shape] at run
  rw [show c.indices 131014=_ from out] at vals old
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ready hr run,halted_sequence _ _ _ hh,by omega,vals,?_⟩
  intro x hx;exact (old x hx).trans (congrFun mem x)
end NLARootBatch.Packed
end
