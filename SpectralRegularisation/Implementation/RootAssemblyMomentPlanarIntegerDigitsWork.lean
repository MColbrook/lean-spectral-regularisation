module

public import SpectralRegularisation.Implementation.RootAssemblyMomentPlanarIntegerGramWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLARootBatch.Packed
open scoped Matrix.Norms.L2Operator

/-- Read the already integral word of one completed physical plane. -/
def storedGramDigit (f:MachineState) (rows cols:ℕ) (part:Bool) (i j:ℕ):ℤ:=
  ⌊f.memory (planeAddress (f.indices 185204) (rows*cols) (i*cols+j) part)⌋

theorem PlanarIntegerGram.digits {n d p rows cols:ℕ}{R:ℕ→ℕ→ℂ}
    {row:Fin rows→Fin (n-d)} {col:Fin cols→Fin (n-d)} {f:MachineState}
    (cert:PlanarIntegerGram n d p rows cols R row col f):
    let b:=momentPackingBits n p
    let h:=groupMesh b
    let M:=storedGramDigit f rows cols
    (∀ part,∀ i<rows,∀ j<cols,f.memory (planeAddress (f.indices 185204) (rows*cols) (i*cols+j) part)=(M part i j:ℝ) ∧
      |(M part i j:ℝ)*h|≤1 ∧ -(groupMantissa b:ℤ)≤ M part i j ∧ M part i j≤(groupMantissa b:ℤ)) ∧
    (∀ (i:Fin rows)(j:Fin cols),‖32*(h:ℂ)*(⟨(M false i j:ℝ),(M true i j:ℝ)⟩:ℂ)-
      ((tailMatrix d n R)ᴴ*tailMatrix d n R) (row i) (col j)‖≤2*((2:ℝ)^p)⁻¹):=by
  intro b h M
  have digits (i:Fin rows)(j:Fin cols):=cert.entries i j
  constructor
  · intro part i hi j hj
    obtain ⟨x,y,real,imag,rx,iy,lx,ux,ly,uy,_⟩:=digits ⟨i,hi⟩ ⟨j,hj⟩
    have ax:M false i j=x:=by simp [M,storedGramDigit,real]
    have ay:M true i j=y:=by simp [M,storedGramDigit,imag]
    cases part
    · rw [ax];exact ⟨real,rx,lx,ux⟩
    · rw [ay];exact ⟨imag,iy,ly,uy⟩
  · intro i j
    obtain ⟨x,y,real,imag,_,_,_,_,_,_,acc⟩:=digits i j
    have ax:M false i j=x:=by simp [M,storedGramDigit,real]
    have ay:M true i j=y:=by simp [M,storedGramDigit,imag]
    rw [ax,ay];exact acc
end NLARootBatch.MomentConstruction
end
