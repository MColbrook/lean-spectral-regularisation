module

public import SpectralRegularisation.Implementation.RootBatchPackedSignQuantArrayWork
public import SpectralRegularisation.Implementation.RootBatchPackedSignPrecomputeFrameWork
public import SpectralRegularisation.Implementation.RootBatchResidentSignedTablesWork

@[expose] public section

/-! Complete preparation of one real signed-query table from strided
real words. The integer rectangle, initial biases, packed columns and
final row biases are produced by actual programs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def realTable := sequenceProgram QuantArray.arrayCode Prepare.prepare
def tableInteger (n : ℕ) (s : MachineState) (e : ℝ) (i j : ℕ) := meshInt (QuantArray.atWord s (i*n+j)) e

theorem install_real_table (s : MachineState) (pc : s.pc=0) (bits H rows n : ℕ) (e : ℝ) (ep : 0<e)
    (db : 2*H<2^bits) (qfirst : s.indices 131074=0) (qb : s.indices 131012=bits)
    (qe : s.registers 131027=e) (qh : s.registers 131028=(H:ℝ)) (qd : s.registers 131029=(2:ℝ)^bits)
    (count : s.indices 131070=rows*n)
    (rawBefore : ∀ i<rows*n,s.indices 131071+i*s.indices 131072<s.indices 131073)
    (range : ∀ i<rows*n,-(H:ℝ)*e≤QuantArray.atWord s i ∧ QuantArray.atWord s i≤(H:ℝ)*e)
    (first : s.indices 131045=0) (height : s.indices 131040=rows) (dim : s.indices 131041=n)
    (hH : s.registers 131042=(H:ℝ)) (rd : s.registers 131041=((2^bits:ℕ):ℝ))
    (src : s.indices 131042=s.indices 131073) (apart : s.indices 131073+rows*n≤s.indices 131043)
    (out : s.indices 131043+rows≤s.indices 131044) :
    ∃ t f,execute realTable t s=some f ∧ Halted realTable f ∧
      t≤rows*n*(7*bits+26)+4*rows+n*(15*rows+12)+10 ∧
      Resident bits rows n (H:ℤ) (tableInteger n s e) (s.indices 131044) (s.indices 131043) f.memory ∧
      (∀ i<rows,∀ j<n,-(H:ℤ)≤tableInteger n s e i j ∧ tableInteger n s e i j≤(H:ℤ) ∧
        |QuantArray.atWord s (i*n+j)-(tableInteger n s e i j:ℝ)*e|≤e) ∧
      (∀ x,x<s.indices 131073 → f.memory x=s.memory x) := by
  obtain ⟨t,mid,ex,halt,c,ints,fr,ix,reg⟩:=QuantArray.quant_array s pc bits H e qfirst qb qe qh qd ep db
    (by simpa only [count] using rawBefore) (by simpa only [count] using range)
  let a:={mid with pc:=0}
  have ni (i : ℕ) (l : 3 ≤ i) (ne : i≠131020) (sm : i<131074) : a.indices i=s.indices i:=ix i l ne (Or.inl sm)
  have rg (i : ℕ) (l : 131033 ≤ i) : a.registers i=s.registers i:=reg i (by omega) (by omega) (Or.inr l)
  have hi (i j : ℕ) (ir : i<rows) (jn : j<n) : i*n+j<rows*n:=by
    calc
      _ < i*n+n := Nat.add_lt_add_left jn _
      _ = (i+1)*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have mat (i : ℕ) (ir : i<rows) (j : ℕ) (jn : j<n) : Prepare.word a i j=(tableInteger n s e i j:ℝ):=by
    unfold Prepare.word
    rw [ni 131042 (by decide) (by decide) (by decide),ni 131041 (by decide) (by decide) (by decide),src,dim]
    exact ints _ (count ▸ hi i j ir jn)
  have ab:=ni 131043 (by decide) (by decide) (by decide)
  have ac:=ni 131044 (by decide) (by decide) (by decide)
  obtain ⟨u,last,run,hp,clk,columns,bias,frame⟩:=Prepare.prepared a rfl bits rows n (H:ℤ) (tableInteger n s e)
    ((ni _ (by decide) (by decide) (by decide)).trans first) ((ni _ (by decide) (by decide) (by decide)).trans height)
    ((ni _ (by decide) (by decide) (by decide)).trans dim) (by simpa only [Int.cast_natCast] using (rg _ (by decide)).trans hH)
    ((rg _ (by decide)).trans rd) mat (by rw [ni 131042 (by decide) (by decide) (by decide),src,ab];exact apart)
    (by rw [ab,ac];exact out)
  have all:=execute_sequence QuantArray.arrayCode Prepare.prepare s mid last t u ex halt run
  have stop:=halted_sequence QuantArray.arrayCode Prepare.prepare last hp
  refine ⟨_,_,all,stop,by rw [count] at c;omega,⟨?_,?_⟩,?_,?_⟩
  · simpa only [relocateState,ac] using columns
  · simpa only [relocateState,ab] using bias
  · intro i ir j jn
    let x:=QuantArray.atWord s (i*n+j)
    have inside:=range _ (hi i j ir jn)
    change -(H:ℝ)*e≤x ∧ x≤(H:ℝ)*e at inside
    have low : ((-(H:ℤ):ℤ):ℝ)*e≤x:=by simpa using inside.1
    have floorlow : -(H:ℤ)≤meshInt x e:=Int.le_floor.mpr ((le_div_iff₀ ep).2 low)
    have fl : (meshInt x e:ℝ)≤x/e:=Int.floor_le _
    have fu : x/e<(meshInt x e:ℝ)+1:=Int.lt_floor_add_one _
    have down:=(le_div_iff₀ ep).1 fl
    have before:=(div_lt_iff₀ ep).1 fu
    have top : (meshInt x e:ℝ)≤H:=(mul_le_mul_iff_left₀ ep).mp (down.trans inside.2)
    exact ⟨floorlow,by exact_mod_cast top,by change |x-(meshInt x e:ℝ)*e|≤e;rw [abs_of_nonneg (by linarith)];nlinarith only [before]⟩
  · intro x xb
    exact (frame x (Or.inl (ab ▸ (by omega))) (Or.inl (ac ▸ (by omega)))).trans (fr x (Or.inl xb))

end NLARootBatch.Packed
end
