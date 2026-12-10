module

public import SpectralRegularisation.Implementation.RootAssemblyMomentActualIntegerRectangleWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentBothIntegerGramsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLARootBatch.Packed NLANaturalIndexCode
open scoped Matrix.Norms.L2Operator

structure PlanarIntegerGram (n d p rows cols:ℕ) (R:ℕ→ℕ→ℂ)
    (row:Fin rows→Fin (n-d)) (col:Fin cols→Fin (n-d)) (f:MachineState):Prop where
  dimensions:f.indices 185202=rows ∧ f.indices 185203=cols
  span:f.indices 185204+2*(rows*cols)≤f.indices 31
  entries:∀ (i:Fin rows)(j:Fin cols),∃ realDigit imagDigit:ℤ,
    let b:=momentPackingBits n p
    let h:=groupMesh b
    let z:ℂ:=⟨(realDigit:ℝ),(imagDigit:ℝ)⟩
    f.memory (planeAddress (f.indices 185204) (rows*cols) (i.val*cols+j.val) false)=realDigit ∧
    f.memory (planeAddress (f.indices 185204) (rows*cols) (i.val*cols+j.val) true)=imagDigit ∧
    |(realDigit:ℝ)*h|≤1 ∧ |(imagDigit:ℝ)*h|≤1 ∧
    -(groupMantissa b:ℤ)≤ realDigit ∧ realDigit≤(groupMantissa b:ℤ) ∧
    -(groupMantissa b:ℤ)≤ imagDigit ∧ imagDigit≤(groupMantissa b:ℤ) ∧
    ‖32*(h:ℂ)*z-((tailMatrix d n R)ᴴ*tailMatrix d n R) (row i) (col j)‖≤2*((2:ℝ)^p)⁻¹

def extendOrdinal {m k:ℕ}(r:Fin m→Fin k)(i:ℕ):ℕ:=if hi:i<m then (r ⟨i,hi⟩).val else 0

theorem actual_planar_integer_gram (side:Bool)(a:MachineState)(pc:a.pc=0)(n d p rows cols:ℕ)(R:ℕ→ℕ→ℂ)
    (row:Fin rows→Fin (n-d))(col:Fin cols→Fin (n-d))
    (src:IntegerGramBank n d p R (a.indices (mantissaPort side)) a)
    (stride:a.indices 187462=n-d)(rsize:a.indices 190481=rows)(csize:a.indices 190483=cols)
    (rLive:a.indices 190480+rows≤a.indices 31)(cLive:a.indices 190482+cols≤a.indices 31)
    (rword:∀i:Fin rows,a.memory (a.indices 190480+i.val)=((row i).val:ℝ))
    (cword:∀j:Fin cols,a.memory (a.indices 190482+j.val)=((col j).val:ℝ)):
    ∃t f,execute (integerRectangle side) t a=some f ∧ Halted (integerRectangle side) f ∧
      t≤rows*(cols*(55+22*Nat.clog 2 (n-d))+7)+13 ∧ PlanarIntegerGram n d p rows cols R row col f ∧
      f.indices 185204=a.indices 31 ∧ f.indices 31=a.indices 31+2*(rows*cols) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      (∀ v,rectIndex v → v∉(rectArgs side).map destination → f.indices v=a.indices v) ∧
      (∀ v,rectReal v → f.registers v=a.registers v):=by
  have rw0(i:ℕ)(hi:i<rows):a.memory (a.indices 190480+i)=(extendOrdinal row i:ℝ) ∧ extendOrdinal row i<n-d:=by
    simpa [extendOrdinal,hi] using And.intro (rword ⟨i,hi⟩) (row ⟨i,hi⟩).isLt
  have cw0(j:ℕ)(hj:j<cols):a.memory (a.indices 190482+j)=(extendOrdinal col j:ℝ) ∧ extendOrdinal col j<n-d:=by
    simpa [extendOrdinal,hj] using And.intro (cword ⟨j,hj⟩) (col ⟨j,hj⟩).isLt
  obtain ⟨t,f,ex,hh,time,values,memory,fr,fc,ptr,top,indices,reals⟩:=
    gather_integer_rectangle side a pc (n-d) rows cols (extendOrdinal row) (extendOrdinal col)
      stride rsize csize src.span rLive cLive rw0 cw0
  refine ⟨t,f,ex,hh,time,⟨⟨fr,fc⟩,by rw [ptr,top],?_⟩,ptr,top,memory,indices,reals⟩
  intro i j
  obtain ⟨zr,zi,read,xr,xi,lowR,highR,lowI,highI,acc⟩:=src.entries (row i) (col j)
  refine ⟨zr,zi,?_,?_,xr,xi,lowR,highR,lowI,highI,acc⟩
  · rw [ptr,values i.val i.isLt j.val j.isLt false]
    have rr := congrArg Complex.re read
    change a.memory (a.indices (mantissaPort side)+2*((col j).val*(n-d)+(row i).val))=(zr:ℝ) at rr
    simpa [cellSourceValue,extendOrdinal,i.isLt,j.isLt] using rr
  · rw [ptr,values i.val i.isLt j.val j.isLt true]
    have ii := congrArg Complex.im read
    change a.memory (a.indices (mantissaPort side)+2*((col j).val*(n-d)+(row i).val)+1)=(zi:ℝ) at ii
    simpa [cellSourceValue,extendOrdinal,i.isLt,j.isLt] using ii
end NLARootBatch.MomentConstruction
end
