module

public import SpectralRegularisation.Implementation.RootBatchQRAppendPrimalPlaneWork
public import SpectralRegularisation.Implementation.RootBatchQRAppendAdjointPlaneWork
public import SpectralRegularisation.Implementation.RootBatchPackedSignQuantArrayWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def planeResident (adj : Bool) (bits N j : ℕ) (H : ℤ) (M : ℕ→ℕ→ℤ) (add bias : ℕ) (mem : ℕ→ℝ) : Prop:=
  if adj then Resident bits j N H M bias add mem else Resident bits N j H M add bias mem
def nextComponent (adj : Bool) (M : ℕ→ℕ→ℤ) (i j : ℕ):=if adj then M j i else M i j
def quantizedExtension (adj : Bool):=sequenceProgram QuantArray.arrayCode (extendOnePlane adj)

/-- Quantize the current ordinary strided column and append its actual
new digits to the existing table. Both traversals have the same linear
N times bits ledger and retain the old packed representation in place. -/
theorem quantized_extension (adj : Bool) (a : MachineState) (pc : a.pc=0) (N j bits H : ℕ) (M : ℕ→ℕ→ℤ) (e : ℝ)
    (first : a.indices 131074=0) (kb : a.indices 131012=bits) (mesh : a.registers 131027=e) (shift : a.registers 131028=(H:ℝ))
    (radix : a.registers 131029=(2:ℝ)^bits) (ep : 0<e) (db : 2*H<2^bits)
    (num : a.indices 131070=N) (loc : ∀ i<N,a.indices 131071+i*a.indices 131072<a.indices 131073)
    (inside : ∀ i<N,-(H:ℝ)*e≤QuantArray.atWord a i ∧ QuantArray.atWord a i≤(H:ℝ)*e)
    (digit : ∀ i<N,meshInt (QuantArray.atWord a i) e=nextComponent adj M i j)
    (start : a.indices 178010=0) (dim : a.indices 178000=N) (unit : a.indices 178001=1) (next : a.indices 178003=j)
    (bind : a.indices 178002=a.indices 131073) (cap1 : a.indices 178004+N≤a.indices 131073) (cap2 : a.indices 178006+(j+1)≤a.indices 131073)
    (space : a.indices 178006+(j+1)≤a.indices 178004 ∨ a.indices 178004+N≤a.indices 178006)
    (old : planeResident adj bits N j (H:ℤ) M (a.indices 178006) (a.indices 178004) a.memory)
    (Hword : a.registers 178010=(H:ℝ)) (D : a.registers 178011=((2^bits:ℕ):ℝ))
    (power : a.registers 178012=((2^bits:ℕ):ℝ)^j) (zero : a.registers 178016=0) (place : a.registers 178018=1) :
    ∃ t f,execute (quantizedExtension adj) t a=some f ∧ Halted (quantizedExtension adj) f ∧
      t≤N*(7*bits+26)+13*N+6 ∧ planeResident adj bits N (j+1) (H:ℤ) M (a.indices 178006) (a.indices 178004) f.memory ∧
      (∀ x,x<a.indices 131073 → x≠a.indices 178006+j → (x<a.indices 178004 ∨ a.indices 178004+N≤x) → f.memory x=a.memory x) :=by
  obtain ⟨t,g,go,hg,cost,words,kept,indices,regs⟩:=QuantArray.quant_array a pc bits H e first kb mesh shift radix ep db
    (fun i hi=>loc i (num ▸ hi)) (fun i hi=>inside i (num ▸ hi))
  let c:={g with pc:=0}
  have ix (k : ℕ) (h : 178000≤k) : c.indices k=a.indices k:=indices k (by omega) (by omega) (by omega)
  have re (k : ℕ) (h : 178000≤k) : c.registers k=a.registers k:=regs k (by omega) (by omega) (by omega)
  have pos : c.indices 178002=a.indices 131073:=(ix _ (by decide)).trans bind
  have dig (i : ℕ) (hi : i<N) : c.memory (c.indices 178002+i)=(nextComponent adj M i j:ℝ):=by
    rw [pos];exact (words i (num ▸ hi)).trans (congrArg (fun z : ℤ=>(z:ℝ)) (digit i hi))
  have saved (x : ℕ) (hx : x<a.indices 131073) : c.memory x=a.memory x:=kept x (Or.inl hx)
  have tab : planeResident adj bits N j (H:ℤ) M (c.indices 178006) (c.indices 178004) c.memory:=by
    rw [ix _ (by decide),ix _ (by decide)];cases adj
    · exact old.transport _ (by omega) cap1 saved
    · exact old.transport _ cap1 (by omega) saved
  have split' : c.indices 178006+(j+1)≤c.indices 178004 ∨ c.indices 178004+N≤c.indices 178006:=by
    rw [ix _ (by decide),ix _ (by decide)];exact space
  have sep : c.indices 178002+N≤c.indices 178004 ∨ c.indices 178004+N≤c.indices 178002:=by
    right;rw [pos,ix _ (by decide)];exact cap1
  have ex : ∃ u f,execute (extendOnePlane adj) u c=some f ∧ Halted (extendOnePlane adj) f ∧ u≤13*N+4 ∧
      planeResident adj bits N (j+1) (H:ℤ) M (c.indices 178006) (c.indices 178004) f.memory ∧
      ∀ x,x≠c.indices 178006+j → (x<c.indices 178004 ∨ c.indices 178004+N≤x) → f.memory x=c.memory x:=by
    cases adj
    · exact extend_primal_table c rfl N j bits _ M ((ix _ (by decide)).trans start) ((ix _ (by decide)).trans dim)
        ((ix _ (by decide)).trans unit) ((ix _ (by decide)).trans next) sep split' tab
        ((re _ (by decide)).trans Hword) ((re _ (by decide)).trans D) ((re _ (by decide)).trans zero) ((re _ (by decide)).trans place) dig
    · exact extend_adjoint_table c rfl N j bits _ M ((ix _ (by decide)).trans start) ((ix _ (by decide)).trans dim)
        ((ix _ (by decide)).trans unit) ((ix _ (by decide)).trans next) sep split' tab
        ((re _ (by decide)).trans Hword) ((re _ (by decide)).trans power) ((re _ (by decide)).trans zero) dig
  obtain ⟨u,f,app,hf,delay,tables,oldmem⟩:=ex
  rw [num] at cost
  rw [ix _ (by decide),ix _ (by decide)] at tables oldmem
  exact ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hg app,halted_sequence _ _ _ hf,by omega,tables,
    fun x hx ne out=>(oldmem x ne out).trans (saved x hx)⟩
end NLARootBatch.Packed
end
