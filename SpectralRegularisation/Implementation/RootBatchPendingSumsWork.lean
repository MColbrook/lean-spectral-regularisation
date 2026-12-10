module

public import SpectralRegularisation.Implementation.RootBatchPendingPacketWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialDataWork

@[expose] public section

/-! Mathematical decoding of the physical pending records. A new record
updates the current matrix in its reference coordinates and the proxy
with its own nominal factors, with all older contributions unchanged. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log
open DeterministicSpectralRegularisation Matrix NLARootLocalStagePotential

structure Term (n : ℕ) where
  t : ℂ
  a : Fin n→ℂ
  b : Fin n→ℂ
  u0 : Fin n→ℝ
  v0 : Fin n→ℝ

def storedTerm (n T : ℕ) (mem : ℕ→ℝ) : Term n :=
  ⟨⟨mem T,mem (T+1)⟩,
    fun i=>NLAPolynomialDegree.readComplex mem (T+2) i.val,
    fun i=>NLAPolynomialDegree.readComplex mem (T+2+2*n) i.val,
    fun i=>mem (T+2+4*n+i.val),fun i=>mem (T+2+5*n+i.val)⟩

def inputTerm (n : ℕ) (s : MachineState) : Term n :=
  ⟨⟨s.registers 4,s.registers 5⟩,
    fun i=>NLAPolynomialDegree.readComplex s.memory (s.indices 130803) i.val,
    fun i=>NLAPolynomialDegree.readComplex s.memory (s.indices 130804) i.val,
    fun i=>s.memory (s.indices 130805+i.val),fun i=>s.memory (s.indices 130806+i.val)⟩

def actual {n : ℕ} (X W : CMatrix n) (r : Term n) : CMatrix n :=
  r.t • rowOuter (X *ᵥ r.a) (r.b ᵥ* W)

def nominal {n : ℕ} (r : Term n) : CMatrix n :=
  r.t • rowOuter (fun i=>(r.u0 i:ℂ)) (fun i=>(r.v0 i:ℂ))

def currentMatrix {n : ℕ} (initial X W : CMatrix n) (base k : ℕ) (mem : ℕ→ℝ) : CMatrix n :=
  initial+∑ j∈Finset.range k,actual X W (storedTerm n (recordBase n base j) mem)

def proxyMatrix {n : ℕ} (initial : CMatrix n) (base k : ℕ) (mem : ℕ→ℝ) : CMatrix n :=
  initial+∑ j∈Finset.range k,nominal (storedTerm n (recordBase n base j) mem)

theorem read_array {k dst src : ℕ} {mem orig : ℕ→ℝ}
    (w : ∀ j,j<2*k→mem (dst+j)=orig (src+j)) (i : Fin k) :
    NLAPolynomialDegree.readComplex mem dst i.val=NLAPolynomialDegree.readComplex orig src i.val := by
  unfold NLAPolynomialDegree.readComplex
  have ii:=i.isLt
  exact Complex.ext (w (2*i.val) (by omega)) (by simpa only [Nat.add_assoc] using w (2*i.val+1) (by omega))

theorem packet_term {n T : ℕ} {s : MachineState} {mem : ℕ→ℝ} (p : Packet n T s mem) :
    storedTerm n T mem=inputTerm n s := by
  unfold storedTerm inputTerm
  congr 1
  · exact Complex.ext p.scalarRe p.scalarIm
  · funext i;exact read_array p.actualA i
  · funext i;exact read_array p.actualB i
  · funext i;exact p.nominalU _ i.isLt
  · funext i;exact p.nominalV _ i.isLt

theorem old_term {n base k j : ℕ} {s : MachineState} {mem : ℕ→ℝ} (p : Packet n (recordBase n base k) s mem)
    (before : j<k) : storedTerm n (recordBase n base j) mem=storedTerm n (recordBase n base j) s.memory := by
  let T:=recordBase n base j
  let L:=recordBase n base k
  have tail : T+(6*n+2)≤L:=by
    have h:=Nat.mul_le_mul_left (6*n+2) (show j+1≤k by omega)
    rw [Nat.mul_add,Nat.mul_one] at h
    dsimp [L,T,recordBase];omega
  have frame (x : ℕ) (h : x<L) : mem x=s.memory x:=p.memory x (Or.inl h)
  change storedTerm n T mem=storedTerm n T s.memory
  unfold storedTerm
  congr 1
  · exact Complex.ext (frame _ (by omega)) (frame _ (by omega))
  · funext i;unfold NLAPolynomialDegree.readComplex;congr 1 <;> apply frame <;> have:=i.isLt <;> omega
  · funext i;unfold NLAPolynomialDegree.readComplex;congr 1 <;> apply frame <;> have:=i.isLt <;> omega
  · funext i;exact frame _ (by have:=i.isLt;omega)
  · funext i;exact frame _ (by have:=i.isLt;omega)

theorem pending_sum_update {n base k : ℕ} (B0 E0 X W : CMatrix n) (s : MachineState) (mem : ℕ→ℝ)
    (p : Packet n (recordBase n base k) s mem) :
    currentMatrix B0 X W base (k+1) mem=currentMatrix B0 X W base k s.memory+actual X W (inputTerm n s) ∧
    proxyMatrix E0 base (k+1) mem=proxyMatrix E0 base k s.memory+nominal (inputTerm n s) := by
  have sum (f : Term n→CMatrix n) :
      (∑ j∈Finset.range k,f (storedTerm n (recordBase n base j) mem))=
      ∑ j∈Finset.range k,f (storedTerm n (recordBase n base j) s.memory):=by
    apply Finset.sum_congr rfl
    intro j hj;rw [old_term p (Finset.mem_range.mp hj)]
  constructor
  · simp only [currentMatrix,Finset.sum_range_succ,packet_term p,sum (actual X W),add_assoc]
  · simp only [proxyMatrix,Finset.sum_range_succ,packet_term p,sum nominal,add_assoc]

end NLARootBatch.Log
end
