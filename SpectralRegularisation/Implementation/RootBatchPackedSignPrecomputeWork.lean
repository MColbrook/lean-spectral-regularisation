module

public import SpectralRegularisation.Implementation.RootBatchPackedSignPrepareTableWork
public import SpectralRegularisation.Implementation.RootBatchPackedSignInitialBiasWork

@[expose] public section

/-! Initial bias is computed, not supplied by the caller. The full
field-machine preprocessing returns the columns and biases expected
by the signed query while preserving the original matrix rectangle. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Packed.Prepare
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def prepare := sequenceProgram initBias tableCode

theorem prepared (s : MachineState) (pc : s.pc=0) (bits rows n : ℕ) (H : ℤ)
    (M : ℕ→ℕ→ℤ) (first : s.indices 131045=0) (rh : s.indices 131040=rows) (nw : s.indices 131041=n)
    (hh : s.registers 131042=(H:ℝ)) (rd : s.registers 131041=((2^bits:ℕ):ℝ))
    (rectangle : ∀ i<rows,∀ j<n,word s i j=(M i j:ℝ))
    (apart : s.indices 131042+rows*n≤s.indices 131043) (out : s.indices 131043+rows≤s.indices 131044) :
    ∃ t f,execute prepare t s=some f ∧ Halted prepare f ∧ t≤4*rows+n*(15*rows+12)+8 ∧
      (∀ j<n,f.memory (s.indices 131044+j)=(preparePackedMatrix bits rows n H M).columns j) ∧
      (∀ i<rows,f.memory (s.indices 131043+i)=(preparePackedMatrix bits rows n H M).rowBias i) ∧
      (∀ x,(x<s.indices 131043 ∨ s.indices 131043+rows≤x) →
        (x<s.indices 131044 ∨ s.indices 131044+n≤x) → f.memory x=s.memory x) := by
  obtain ⟨mid,ei,hi,biasWords,safe,ix,reg⟩:=fill_correct s pc
  let a:={mid with pc:=0}
  have ni (r : ℕ) (lo : r<131061) : a.indices r=s.indices r:=ix r (Or.inl lo)
  have rr (r : ℕ) (lo : r<131061) : a.registers r=s.registers r:=reg r (Or.inl lo)
  have ah : a.indices 131040=rows:=(ni _ (by decide)).trans rh
  have an : a.indices 131041=n:=(ni _ (by decide)).trans nw
  have ab : a.indices 131043=s.indices 131043:=ni _ (by decide)
  have ac : a.indices 131044=s.indices 131044:=ni _ (by decide)
  have rowmem (i j : ℕ) (ir : i<rows) (jn : j<n) : word a i j=(M i j:ℝ):=by
    simp only [word,ni 131042 (by decide),an]
    have span : i*n+j<rows*n:=by
      calc
        _ < i*n+n := Nat.add_lt_add_left jn _
        _ = (i+1)*n := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    rw [show a.memory (s.indices 131042+(i*n+j))=s.memory _ from safe _ (Or.inl (by omega))]
    simpa only [word,nw] using rectangle i ir j jn
  have initial (i : ℕ) (ir : i<rows) : a.memory (a.indices 131043+i)=n*(H:ℝ)^2:=by
    rw [ab]
    simpa only [a,initialBias,nw,hh] using biasWords i (rh ▸ ir)
  obtain ⟨t,f,ex,halt,c,columns,bias,frame⟩:=correct_prepared_words a rfl bits rows n H M
    ((ni _ (by decide)).trans first) ah an ((rr _ (by decide)).trans hh) ((rr _ (by decide)).trans rd)
    (fun i hi j hj=>rowmem i j hi hj) initial (by rw [ni 131042 (by decide),ab];exact apart) (by rwa [ab,ac])
  have all:=execute_sequence initBias tableCode s mid f (4*s.indices 131040+6) t ei hi ex
  have stop:=halted_sequence initBias tableCode f halt
  refine ⟨_,_,all,stop,?_,?_,?_,?_⟩
  · rw [rh];omega
  · simpa only [relocateState,ac] using columns
  · simpa only [relocateState,ab] using bias
  · intro x hb hc
    exact (frame x (ab ▸ hb) (ac ▸ hc)).trans (safe x (by simpa only [rh] using hb))

end NLARootBatch.Packed.Prepare
end
