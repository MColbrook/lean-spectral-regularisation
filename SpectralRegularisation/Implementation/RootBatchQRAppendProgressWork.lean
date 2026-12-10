module

public import SpectralRegularisation.Implementation.RootBatchQRPlaneSlotsWork
public import SpectralRegularisation.Implementation.RootBatchQRAppendPlaneFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANodewiseQuotient
abbrev QRPlaneKey:=Bool×Bool
def qrPlaneData (a : MachineState) (key : QRPlaneKey) (N rank b : ℕ) (mat : Bool→Bool→ℕ→ℕ→ℝ) (mem : ℕ→ℝ):=
  planeResident key.1 (26*(8*b)) N rank (groupMantissa (8*b):ℤ) (qrEntryInt b (mat key.1) key.2)
    (a.indices (qrExtra key.1 key.2)) (a.indices (qrActive key.1 key.2)) mem
structure QRAppendSet (a : MachineState) (N j b B : ℕ) (mat : Bool→Bool→ℕ→ℕ→ℝ) : Prop where
  placement : QRPlanePlacement a N B
  dim : a.indices 178100=N
  rank : a.indices 178101=j
  less : j<N
  pos : 1≤N
  budget : (2*N)^4≤2^b
  bits : a.indices 178102=26*(8*b)
  mesh : a.registers 178100=groupMesh (8*b)
  shift : a.registers 178101=(groupMantissa (8*b):ℝ)
  radix : a.registers 178102=((2^(26*(8*b)):ℕ):ℝ)
  pow : a.registers 178144=((2^(26*(8*b)):ℕ):ℝ)^j
  earlier : ∀ adj,B+8*N≤a.indices (qrOrdinaryColumn adj)
  input : ∀ adj,a.indices (qrOrdinaryColumn adj)+2*N≤a.indices 31
  values : ∀ adj imag,∀ i<N,complexPlane imag (complexWord a.memory (a.indices (qrOrdinaryColumn adj)+2*i))=
    qrNextReal adj (mat adj imag) i j
  bounded : ∀ adj imag,∀ i<N,|qrNextReal adj (mat adj imag) i j|≤1
  tables : ∀ k,qrPlaneData a k N j b mat a.memory
structure QRAppendProgress (a s : MachineState) (N j b B : ℕ) (mat : Bool→Bool→ℕ→ℕ→ℝ) (done : List QRPlaneKey) : Prop where
  top : s.indices 31=a.indices 31
  high : ∀ k,178100≤k → s.indices k=a.indices k
  re : ∀ k,178100≤k → s.registers k=a.registers k
  outside : ∀ x,x<a.indices 31 → (x<B ∨ B+8*N≤x) → s.memory x=a.memory x
  tables : ∀ k,qrPlaneData a k N (if k∈done then j+1 else j) b mat s.memory
theorem QRAppendSet.initial {a : MachineState} {N j b B : ℕ} {mat : Bool→Bool→ℕ→ℕ→ℝ}
    (book : QRAppendSet a N j b B mat) : QRAppendProgress a a N j b B mat []:=
  ⟨rfl,fun _ _=>rfl,fun _ _=>rfl,fun _ _ _=>rfl,fun k=>by simpa using book.tables k⟩
theorem saved_ordinary_column {a s : MachineState} {N j b B : ℕ} {mat : Bool→Bool→ℕ→ℕ→ℝ} {done : List QRPlaneKey}
    (book : QRAppendSet a N j b B mat) (prior : QRAppendProgress a s N j b B mat done) (adj : Bool) (i : ℕ) (hi : i<N) :
    complexWord s.memory (s.indices (qrOrdinaryColumn adj)+2*i)=complexWord a.memory (a.indices (qrOrdinaryColumn adj)+2*i):=by
  rw [prior.high _ (by cases adj <;> decide)]
  have span:=book.input adj;have below:=book.earlier adj
  apply Complex.ext <;> apply prior.outside <;> first | omega | exact Or.inr (by omega)
end NLARootBatch.Packed
end
