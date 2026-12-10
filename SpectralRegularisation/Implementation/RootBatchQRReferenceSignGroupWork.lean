module

public import SpectralRegularisation.Implementation.RootBatchQRRectangularSignComponentWork
public import SpectralRegularisation.Implementation.RootBatchQRSignQueryControlWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

theorem SignedCoordinateTable.transport {a f : MachineState} {side : Bool} {n m b : ℕ} {z : ℕ→ℕ→ℂ}
    (r : SignedCoordinateTable a side n m b z)
    (ix : ∀ k,179000≤k → k≠179019 → f.indices k=a.indices k) (re : ∀ k,179000≤k → f.registers k=a.registers k)
    (mem : ∀ x,x<a.indices 179009 → f.memory x=a.memory x) : SignedCoordinateTable f side n m b z:=by
  have col (p : Bool) : f.indices (signGroupCols p)=a.indices (signGroupCols p):=by apply ix <;> cases p <;> decide
  have bias (p : Bool) : f.indices (signGroupBias p)=a.indices (signGroupBias p):=by apply ix <;> cases p <;> decide
  have out:=ix 179009 (by decide) (by decide)
  refine ⟨(ix _ (by decide) (by decide)).trans r.dim,(ix _ (by decide) (by decide)).trans r.size,(ix _ (by decide) (by decide)).trans r.bits,
    (re _ (by decide)).trans r.shift,(re _ (by decide)).trans r.radix,(re _ (by decide)).trans r.place,(re _ (by decide)).trans r.mesh,
    r.budget,r.amplitude,?_,?_,?_⟩
  · intro p;rw [col,out];exact r.cols p
  · intro p;rw [bias,out];exact r.biases p
  · intro p;rw [col,bias];exact (r.resident p).transport _ (r.cols p) (r.biases p) mem

def referenceSignGroup:=sequenceProgram (referenceGroupComponent false) (referenceGroupComponent true)

theorem reference_sign_group {n m b : ℕ} (a : MachineState) (pc : a.pc=0) (side : Bool)
    (sig : MachineState) (raw nom : Bool→ℕ) (sg : SignBank n sig raw nom)
    (z : ℕ→ℕ→ℂ) (tab : SignedCoordinateTable a side n m b z)
    (signs : ∀ j<n,a.memory (a.indices 179007+j)=sig.memory (raw side+j)) (scaled : a.memory (a.indices 179008)=sig.memory (nom side))
    (rawLive : a.indices 179007+n≤a.indices 179009) (nomLive : a.indices 179008<a.indices 179009) :
    ∃ t f,execute referenceSignGroup t a=some f ∧ Halted referenceSignGroup f ∧ t≤2*(11*n+m*(7*(26*b)+27)+29)+1 ∧
      (∀ p i,i<m → f.memory (signGroupOut a p+i)=∑ j∈Finset.range n,signMatrixWord b side (complexPlane p (z i j))*sig.memory (nom side+j)) ∧
      (∀ x,(x<a.indices 179009 ∨ a.indices 179009+2*m≤x) → f.memory x=a.memory x) ∧ f.indices 31=a.indices 31 ∧
      (∀ k,179000≤k → k≠179019 → f.indices k=a.indices k) ∧ ∀ k,179000≤k → f.registers k=a.registers k:=by
  obtain ⟨u,g,first,hf,ct,real,old⟩:=signed_coordinate_component a pc side false sig raw nom sg z tab signs scaled
  obtain ⟨ix,regs,cap⟩:=sign_query_control false first
  let c:={g with pc:=0}
  have low (x : ℕ) (hx : x<a.indices 179009) : c.memory x=a.memory x:=old x (Or.inl (by simpa [signGroupOut] using hx))
  have next : SignedCoordinateTable c side n m b z:=tab.transport ix regs low
  have raw' (j : ℕ) (hj : j<n) : c.memory (c.indices 179007+j)=sig.memory (raw side+j):=by
    change c.memory (g.indices 179007+j)=_;rw [ix _ (by decide) (by decide),low _ (by omega)];exact signs j hj
  have scaled' : c.memory (c.indices 179008)=sig.memory (nom side):=by
    change c.memory (g.indices 179008)=_;rw [ix _ (by decide) (by decide),low _ nomLive];exact scaled
  obtain ⟨v,f,second,hs,vt,imag,frame⟩:=signed_coordinate_component c rfl side true sig raw nom sg z next raw' scaled'
  obtain ⟨i2,r2,f2⟩:=sign_query_control true second
  have base : signGroupOut c true=a.indices 179009+m:=by unfold signGroupOut;change g.indices 179009+g.indices 179001=_;rw [ix _ (by decide) (by decide),ix _ (by decide) (by decide),tab.size]
  have rePos : signGroupOut a false=a.indices 179009:=by simp [signGroupOut]
  have imPos : signGroupOut a true=a.indices 179009+m:=by simp [signGroupOut,tab.size]
  rw [rePos] at real old
  rw [base] at imag frame
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ first hf second,halted_sequence _ _ _ hs,by omega,?_,?_,f2.trans cap,
    fun k h ne=>(i2 k h ne).trans (ix k h ne),fun k h=>(r2 k h).trans (regs k h)⟩
  · intro p i hi;cases p
    · change f.memory (signGroupOut a false+i)=_;rw [rePos,frame _ (Or.inl (by omega))];exact real i hi
    · change f.memory (signGroupOut a true+i)=_;rw [imPos];exact imag i hi
  · intro x hx;exact (frame x (by rcases hx with h|h <;> omega)).trans (old x (by rcases hx with h|h <;> omega))
end NLARootBatch.Packed
end
