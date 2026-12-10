module

public import SpectralRegularisation.Implementation.RootDiagonalMatrixProgramWork
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

/-! The diagonal loop's physical memory invariant. Input values are read
from the original arbitrary vector, using the proved outside-output frame
and either-order separation. Repetitions and zero values are admitted.
-/
noncomputable section
set_option autoImplicit false
namespace NLARootDiagonalMatrix
open DeterministicSpectralRegularisation NLAPolynomialDegree

def writePair (memory : ℕ→ℝ) (address : ℕ) (z : ℂ) : ℕ→ℝ :=
  Function.update (Function.update memory address z.re) (address+1) z.im

theorem writePair_outside (memory : ℕ→ℝ) (address a : ℕ) (z : ℂ)
    (h0 : a≠address) (h1 : a≠address+1) :
    writePair memory address z a=memory a := by
  simp [writePair,Function.update_of_ne h0,Function.update_of_ne h1]

theorem read_pair (memory : ℕ→ℝ) (base entry index : ℕ) (z : ℂ) :
    readComplex (writePair memory (base+2*entry) z) base index=
      if index=entry then z else readComplex memory base index := by
  by_cases h : index=entry
  · subst index
    apply Complex.ext <;> simp [readComplex,writePair]
  · have h00 : base+2*index≠base+2*entry := by omega
    have h01 : base+2*index≠base+2*entry+1 := by omega
    have h10 : base+2*index+1≠base+2*entry := by omega
    have h11 : base+2*index+1≠base+2*entry+1 := by omega
    rw [if_neg h]
    apply Complex.ext <;>
      simp [readComplex,writePair,Function.update_of_ne h00,Function.update_of_ne h01,
        Function.update_of_ne h10,Function.update_of_ne h11]

theorem row_index_eq_iff {n i j d : ℕ} (hi : i<n) (hj : j<n) (hd : d<n) :
    i*n+j=d*n+d ↔ i=d ∧ j=d := by
  constructor
  · intro h
    have he : i=d := by
      rcases lt_trichotomy i d with hlt|he|hgt
      · have hm : (i+1)*n≤d*n := Nat.mul_le_mul_right n (by omega)
        exfalso; nlinarith only [hm,hj,h]
      · exact he
      · have hm : (d+1)*n≤ i*n := Nat.mul_le_mul_right n (by omega)
        exfalso; nlinarith only [hm,hd,h]
    exact ⟨he,by subst i; omega⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem matrix_index_bound {n i j : ℕ} (hi : i<n) (hj : j<n) : i*n+j<n*n := by
  have hm : (i+1)*n≤n*n := Nat.mul_le_mul_right n (by omega)
  nlinarith only [hm,hj]

structure WriteInv (n source destination : ℕ) (original : ℕ→ℝ)
    (done : ℕ) (s : MachineState) : Prop where
  nCache : s.indices 46000=n
  sourceCache : s.indices 46001=source
  destinationCache : s.indices 46002=destination
  wordCount : s.indices 46010=2*n*n
  one : s.indices 46004=1
  two : s.indices 46005=2
  nArg : s.indices 0=n
  sourceArg : s.indices 15=source
  destinationArg : s.indices 16=destination
  sourcePointer : s.indices 46007=source+2*done
  diagonalPointer : s.indices 46008=destination+2*(done*n+done)
  stride : s.indices 46009=2*(n+1)
  values : ∀ i,i<n → ∀ j,j<n → readComplex s.memory destination (i*n+j)=
    if i=j ∧ i<done then readComplex original source i else 0
  outside : ∀ address,address<destination ∨ destination+2*n*n≤address → s.memory address=original address

theorem WriteInv.pc_transfer {n source destination done : ℕ} {original : ℕ→ℝ}
    {s : MachineState} (h : WriteInv n source destination original done s) (pc : ℕ) :
    WriteInv n source destination original done {s with pc:=pc} :=
  ⟨h.nCache,h.sourceCache,h.destinationCache,h.wordCount,h.one,h.two,h.nArg,h.sourceArg,
    h.destinationArg,h.sourcePointer,h.diagonalPointer,h.stride,h.values,h.outside⟩

theorem WriteInv.next {n source destination done : ℕ} {original : ℕ→ℝ}
    {s : MachineState} (h : WriteInv n source destination original done s) (hd : done<n)
    (hSeparate : source+2*n≤destination ∨ destination+2*n*n≤source) :
    WriteInv n source destination original (done+1)
      (countedLoopBump (writeBody s) 46006 46004 11) := by
  let u:=countedLoopBump (writeBody s) 46006 46004 11
  have hRe : s.memory (source+2*done)=original (source+2*done) := by
    apply h.outside
    rcases hSeparate with hs|hs <;> omega
  have hIm : s.memory (source+2*done+1)=original (source+2*done+1) := by
    apply h.outside
    rcases hSeparate with hs|hs <;> omega
  have hMemory : u.memory=writePair s.memory (destination+2*(done*n+done))
      (readComplex original source done) := by
    simp only [u,countedLoopBump,writeBody,writePair,readComplex,h.sourcePointer,h.diagonalPointer,hRe,hIm]
  refine {
    nCache := by simp [u,countedLoopBump,writeBody,h.nCache]
    sourceCache := by simp [u,countedLoopBump,writeBody,h.sourceCache]
    destinationCache := by simp [u,countedLoopBump,writeBody,h.destinationCache]
    wordCount := by simp [u,countedLoopBump,writeBody,h.wordCount]
    one := by simp [u,countedLoopBump,writeBody,h.one]
    two := by simp [u,countedLoopBump,writeBody,h.two]
    nArg := by simp [u,countedLoopBump,writeBody,h.nArg]
    sourceArg := by simp [u,countedLoopBump,writeBody,h.sourceArg]
    destinationArg := by simp [u,countedLoopBump,writeBody,h.destinationArg]
    sourcePointer := by simp [u,countedLoopBump,writeBody,h.sourcePointer]; omega
    diagonalPointer := by simp [u,countedLoopBump,writeBody,h.diagonalPointer,h.stride]; ring
    stride := by simp [u,countedLoopBump,writeBody,h.stride]
    values := ?_
    outside := ?_ }
  · intro i hi j hj
    rw [hMemory,read_pair]
    by_cases hh : i=done ∧ j=done
    · rcases hh with ⟨rfl,rfl⟩
      simp
    · have hn : i*n+j≠done*n+done := by
        intro he; exact hh ((row_index_eq_iff hi hj hd).mp he)
      rw [if_neg hn,h.values i hi j hj]
      have hc : (i=j ∧ i<done) ↔ (i=j ∧ i<done+1) := by omega
      simp only [hc]
  · intro address ha
    have hb := matrix_index_bound hd hd
    have hlo : destination≤destination+2*(done*n+done) := Nat.le_add_right _ _
    have hhi : destination+2*(done*n+done)+1<destination+2*n*n := by nlinarith only [hb]
    rw [hMemory,writePair_outside _ _ _ _ (by omega) (by omega)]
    exact h.outside address ha

end NLARootDiagonalMatrix
end
