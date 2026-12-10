module

public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialDirectoryWordsWork
public import SpectralRegularisation.Implementation.RootBatchInstallTriangularDescriptorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.Packed

def savedGramNumber (rlist rows clist cols inv:ℕ)(cp bp:Bool→ℕ):ℕ→ℕ
  | 0=>rlist|1=>rows|2=>clist|3=>cols|4=>cp false|5=>cp true|6=>bp false|7=>bp true|11=>inv|_=>0

structure SavedGramCell (ptr floor top N b rows cols rlist clist inv:ℕ)(cp bp:Bool→ℕ)
    (M:Bool→ℕ→ℕ→ℝ)(mem:ℕ→ℝ):Prop where
  record:ptr+12≤floor
  rowLive:rlist+rows≤top
  colLive:clist+cols≤top
  colLow:∀part,floor≤ cp part
  biasLow:∀part,floor≤ bp part
  colEnd:∀part,cp part+cols≤top
  biasEnd:∀part,bp part+rows≤top
  fields:∀x∈liveCellFields,mem (ptr+x.1)=(savedGramNumber rlist rows clist cols inv cp bp x.1:ℝ)
  place:mem (ptr+8)=((2^(26*b):ℕ):ℝ)^rows
  order:2≤N
  width:cols≤N
  precision:(2*N)^4≤2^b
  bounds:∀part i,i<rows → ∀j,j<cols → |M part i j|≤1
  data:∀part,Resident (26*b) rows cols (groupMantissa b:ℤ) (fun i j=>meshInt (M part i j) (groupMesh b))
    (cp part) (bp part) mem

theorem SavedGramCell.transport {ptr floor top top' N b rows cols rlist clist inv:ℕ} {cp bp:Bool→ℕ}
    {M:Bool→ℕ→ℕ→ℝ}{mem mem':ℕ→ℝ}(c:SavedGramCell ptr floor top N b rows cols rlist clist inv cp bp M mem)
    (grow:top≤top')(record:∀o,o<12 → mem' (ptr+o)=mem (ptr+o))
    (storage:∀x,floor≤x → x<top → mem' x=mem x):
    SavedGramCell ptr floor top' N b rows cols rlist clist inv cp bp M mem':=by
  refine ⟨c.record,c.rowLive.trans grow,c.colLive.trans grow,c.colLow,c.biasLow,
    fun p=>(c.colEnd p).trans grow,fun p=>(c.biasEnd p).trans grow,?_,(record 8 (by decide)).trans c.place,
    c.order,c.width,c.precision,c.bounds,?_⟩
  · intro x member
    have small:∀x∈liveCellFields,x.1<12:=by decide +kernel
    exact (record _ (small _ member)).trans (c.fields _ member)
  · intro p;constructor
    · intro j hj
      exact (storage _ (by have:=c.colLow p;omega) (by have:=c.colEnd p;omega)).trans ((c.data p).columns j hj)
    · intro i hi
      exact (storage _ (by have:=c.biasLow p;omega) (by have:=c.biasEnd p;omega)).trans ((c.data p).biases i hi)
end NLARootBatch.MomentConstruction
end
