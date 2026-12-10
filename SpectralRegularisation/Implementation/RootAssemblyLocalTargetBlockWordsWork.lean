module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSlotWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLAPolynomialDegree
structure Block where
  out : ℕ
  width : ℕ
  row0 : ℕ
  col0 : ℕ
  rows : ℕ
  cols : ℕ
  rowActive : ℕ
  colActive : ℕ
  rowId : ℕ
  colId : ℕ
  rowLevel : ℕ
  colLevel : ℕ
  atlas : ℕ
  stride : ℕ
def blockAt(side:Bool)(a:MachineState):Block:=
  ⟨a.indices 193140,a.indices 193141,a.indices 193142,a.indices 193143,a.indices 193144,a.indices 193145,
   a.indices 193146,a.indices 193147,a.indices 193148,a.indices 193149,a.indices 193150,a.indices 193151,
   a.indices (atlasBasePort side),a.indices (atlasStridePort side)⟩
def Block.address(b:Block)(i j:ℕ):ℕ:=b.out+2*((b.row0+i)*b.width+(b.col0+j))
def Block.source(b:Block)(reverse:Bool)(i j:ℕ):ℕ:=
  b.atlas+2*((if reverse then b.colId+j else b.rowId+i)*b.stride+(if reverse then b.rowId+i else b.colId+j))
def Block.entry(b:Block)(mem:ℕ→ℝ)(i j:ℕ):ℂ:=
  if i<b.rowActive ∧ j<b.colActive then
    if b.rowLevel<b.colLevel then star (NLAPolynomialDegree.readComplex mem (b.source true i j) 0) else NLAPolynomialDegree.readComplex mem (b.source false i j) 0
  else 0
structure Block.Live(b:Block):Prop where
  old : b.atlas+2*(b.stride*b.stride)≤b.out
  row : b.rowActive=0 ∨ b.rowId+b.rowActive≤b.stride
  col : b.colActive=0 ∨ b.colId+b.colActive≤b.stride
  fit : b.col0+b.cols≤b.width
theorem block_from_ix(side:Bool)(a f:MachineState)(ix:∀ i,slotIKept i → f.indices i=a.indices i):
    blockAt side f=blockAt side a:=by
  cases side <;> simp only [blockAt,atlasStridePort,atlasBasePort,Bool.false_eq_true,ite_false,ite_true,Block.mk.injEq]
  all_goals exact ⟨ix _ (by decide),ix _ (by decide),ix _ (by decide),ix _ (by decide),ix _ (by decide),ix _ (by decide),ix _ (by decide),ix _ (by decide),ix _ (by decide),ix _ (by decide),ix _ (by decide),ix _ (by decide),ix _ (by decide),ix _ (by decide)⟩
theorem slot_value(side:Bool)(a:MachineState):
    sourceEntry side a=(blockAt side a).entry a.memory (a.indices 193152) (a.indices 193153):=rfl
theorem slot_destination(a:MachineState)(side:Bool):
    entryDestination a=(blockAt side a).address (a.indices 193152) (a.indices 193153):=rfl
theorem Block.entry_before (b:Block)(live:b.Live)(i j:ℕ){s f:ℕ→ℝ}
    (old:∀ z, z < b.out → f z=s z):b.entry f i j=b.entry s i j:=by
  by_cases active:i<b.rowActive ∧ j<b.colActive
  · have ri:b.rowId+i<b.stride:=by have:=live.row;omega
    have ci:b.colId+j<b.stride:=by have:=live.col;omega
    have small(k h:ℕ)(low:k<b.stride)(col:h<b.stride):k*b.stride+h<b.stride*b.stride:=by
      have cap:=Nat.mul_le_mul_right b.stride low
      rw [Nat.succ_mul] at cap;omega
    have read(rev:Bool):NLAPolynomialDegree.readComplex f (b.source rev i j) 0=NLAPolynomialDegree.readComplex s (b.source rev i j) 0:=by
      have room:b.source rev i j+2≤b.out:=by
        have h:=live.old;cases rev
        · have h0:=small _ _ ri ci;unfold Block.source;simp only [Bool.false_eq_true,ite_false];omega
        · have h0:=small _ _ ci ri;unfold Block.source;simp only [ite_true];omega
      apply Complex.ext
      · change f (b.source rev i j+2*0)=s _;exact old _ (by omega)
      · change f (b.source rev i j+2*0+1)=s _;exact old _ (by omega)
    simp only [Block.entry,active,ite_true,read]
  · simp only [Block.entry,active,ite_false]
theorem Block.next_row (b:Block)(i j i' j':ℕ)(fit:b.col0+b.cols≤b.width)
    (lt : i < i') (jl : j < b.cols): b.address i j+2≤b.address i' j':=by
  have order:=Nat.mul_le_mul_right b.width (show b.row0+i+1≤b.row0+i' by omega)
  rw [Nat.add_mul,Nat.one_mul] at order
  unfold Block.address;omega
end NLARootBatch.LocalTarget
end
