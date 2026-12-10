module

public import SpectralRegularisation.Implementation.RootBatchMeasuredDyadicTargetWork
public import SpectralRegularisation.Implementation.RootBatchPackedSignPrecomputeFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def quantizedTable := sequenceProgram QuantArray.arrayCode Prepare.prepare

/-- Quantize an actual strided row-major rectangle and build its column packing
and biases from those words. The temporary digits and packed outputs share
one fresh arena; earlier matrix words and unrelated older data survive. -/
theorem quantize_and_pack (a : MachineState) (pc : a.pc=0) (bits H rows w : ℕ) (e : ℝ)
    (mat : ℕ→ℕ→ℝ) (first : a.indices 131074=0) (kb : a.indices 131012=bits)
    (mesh : a.registers 131027=e) (shift : a.registers 131028=(H:ℝ)) (radix : a.registers 131029=(2:ℝ)^bits)
    (ep : 0<e) (db : 2*H<2^bits) (count : a.indices 131070=rows*w)
    (apart : ∀ k<rows*w,a.indices 131071+k*a.indices 131072<a.indices 131073)
    (bound : ∀ k<rows*w,-(H:ℝ)*e≤QuantArray.atWord a k ∧ QuantArray.atWord a k≤(H:ℝ)*e)
    (raw : ∀ i<rows,∀ j<w,QuantArray.atWord a (i*w+j)=mat i j)
    (start : a.indices 131045=0) (height : a.indices 131040=rows) (width : a.indices 131041=w)
    (inputBase : a.indices 131042=a.indices 131073) (hword : a.registers 131042=(H:ℝ))
    (rad : a.registers 131041=((2^bits:ℕ):ℝ))
    (baseBias : a.indices 131043=a.indices 131073+rows*w) (baseCols : a.indices 131044=a.indices 131043+rows) :
    ∃ t f,execute quantizedTable t a=some f ∧ Halted quantizedTable f ∧
      t≤rows*w*(7*bits+26)+4*rows+w*(15*rows+12)+10 ∧
      Resident bits rows w (H:ℤ) (fun i j=>meshInt (mat i j) e) (a.indices 131044) (a.indices 131043) f.memory ∧
      (∀ x,x<a.indices 131073 → f.memory x=a.memory x) := by
  obtain ⟨t,g,ex,hh,cost,words,saved,ix,regs⟩:=QuantArray.quant_array a pc bits H e first kb mesh shift radix ep db
    (fun i hi=>apart i (count ▸ hi)) (fun i hi=>bound i (count ▸ hi))
  rw [count] at cost
  let c:={g with pc:=0}
  have pidx (k : ℕ) (lo : 131040≤k) (hi : k≤131045) : c.indices k=a.indices k:=
    ix k (by omega) (by omega) (Or.inl (by omega))
  have preg (k : ℕ) (lo : 131040≤k) (hi : k≤131045) : c.registers k=a.registers k:=
    regs k (by omega) (by omega) (Or.inr (by omega))
  have data (i : ℕ) (hi : i<rows) (j : ℕ) (hj : j<w) :
      Prepare.word c i j=(meshInt (mat i j) e:ℝ):=by
    have rowEnd : i*w+w≤rows*w:=by rw [←Nat.succ_mul];exact Nat.mul_le_mul_right _ hi
    unfold Prepare.word;rw [pidx 131042 (by decide) (by decide),pidx 131041 (by decide) (by decide),inputBase,width]
    rw [←raw i hi j hj];exact words (i*w+j) (by omega)
  have ib:=pidx 131043 (by decide) (by decide)
  have ic:=pidx 131044 (by decide) (by decide)
  obtain ⟨u,f,prep,hp,delay,cols,biases,frame⟩:=Prepare.prepared c rfl bits rows w (H:ℤ) (fun i j=>meshInt (mat i j) e)
    ((pidx _ (by decide) (by decide)).trans start) ((pidx _ (by decide) (by decide)).trans height)
    ((pidx _ (by decide) (by decide)).trans width) (by simpa using (preg 131042 (by decide) (by decide)).trans hword)
    ((preg _ (by decide) (by decide)).trans rad) data
    (by rw [pidx 131042 (by decide) (by decide),ib,inputBase,baseBias]) (by rw [ib,ic,baseCols])
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ex hh prep,halted_sequence _ _ _ hp,by omega,⟨?_,?_⟩,?_⟩
  · intro j hj;simpa only [ic,relocateState] using cols j hj
  · intro i hi;simpa only [ib,relocateState] using biases i hi
  · intro x hx;exact (frame x (Or.inl (by rw [ib];omega)) (Or.inl (by rw [ic];omega))).trans (saved x (Or.inl hx))
end NLARootBatch.Packed
end
