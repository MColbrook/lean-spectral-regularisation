module


public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixFrameWork
public import SpectralRegularisation.Implementation.RealWeightedBlockAxpyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisWrite
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement

def addArgs (src dest:ℕ) : List Assignment := [.literal 40 0,
  .add 0 150082 40,.add 20 150082 40,.add 16 src 40,.add 17 dest 40]
def addAt (src dest:ℕ):=sequenceProgram (program (addArgs src dest)) NLARealWeightedBlockAxpy.blockAxpyProgram

/-- In-place addition of one full matrix times real register 8. The same
ordinary program forms both parent-basis signs and the spectral differences. -/
theorem add_at (src dest:ℕ) (s:MachineState) (pHi:47200≤src) (qHi:47200≤dest)
    (room:s.indices src+2*(s.indices 150082*s.indices 150082)≤s.indices dest ∨
      s.indices dest+2*(s.indices 150082*s.indices 150082)≤s.indices src):
    let n:=s.indices 150082
    let x:=s.indices src
    let a:=s.indices dest
    ∃ t f,execute (addAt src dest) t {s with pc:=0}=some f ∧ Halted (addAt src dest) f ∧
      t≤18*(n*n)+5*n+16 ∧
      readMatrix f.memory a n=readMatrix s.memory a n+(s.registers 8:ℂ) • readMatrix s.memory x n ∧
      (∀ j,j<a ∨ a+2*(n*n)≤j → f.memory j=s.memory j) ∧
      (∀ j,47200≤j → f.indices j=s.indices j) ∧ (∀ j,2≤j → f.registers j=s.registers j) := by
  intro n x a
  let g:=run (addArgs src dest) {s with pc:=0}
  have cfg:=program_correct (addArgs src dest) {s with pc:=0} rfl
  have data:g.indices 0=n ∧ g.indices 20=n ∧ g.indices 16=x ∧ g.indices 17=a:=by
    simp [g,n,x,a,addArgs,run,applyAssignment,destination,value,Function.update_apply]
    split_ifs <;> omega
  have sep:x+2*n*n≤a ∨ a+2*n*n≤x:=by simpa only [n,x,a,Nat.mul_assoc] using room
  obtain ⟨t,f,ex,hf,_,time,words,frame,_,_,_,_,idx,reg⟩:=
    NLARealWeightedBlockAxpy.blockAxpyProgram_correct n n x a {g with pc:=0} (le_refl n) sep
      rfl data.1 data.2.1 data.2.2.1 data.2.2.2
  have both:=execute_sequence _ _ {s with pc:=0} g f _ _ cfg.1 cfg.2.1 ex
  have gm:g.memory=s.memory:=run_memory _ _
  have gr:g.registers=s.registers:=run_reals _ _
  refine ⟨_,_,both,halted_sequence _ _ _ hf,?_,?_,?_,?_,?_⟩
  · have size:(addArgs src dest).length=5:=rfl
    change (addArgs src dest).length+1+t≤18*(n*n)+5*n+16
    rw [Nat.mul_assoc] at time
    omega
  · ext i j
    have entry:=NLARealWeightedBlockAxpy.accumulated_complex_entries n n x a {g with pc:=0} f words
      i.val i.isLt j.val j.isLt
    change readMatrix f.memory a n i j=readMatrix s.memory a n i j+(s.registers 8:ℂ)*readMatrix s.memory x n i j
    rw [NLARootSeedDualRowsMeaning.readMatrix_entry,NLARootSeedDualRowsMeaning.readMatrix_entry,
      NLARootSeedDualRowsMeaning.readMatrix_entry]
    simpa only [NLARealWeightedBlockAxpy.complexWord,NLAPolynomialDegree.readComplex,
      Nat.mul_comm n i.val,gm,gr] using entry
  · intro j hj
    refine (frame j ?_).trans (congrFun gm _)
    intro r hr
    have bound:=Nat.mul_le_mul_right n (show r+1≤n by omega)
    rw [Nat.add_mul,one_mul] at bound
    rw [show 2*n*r=2*(r*n) by ring]
    omega
  · intro j hj
    have unchanged:g.indices j=s.indices j:=by apply run_index_outside;simp [addArgs,destination];omega
    exact (idx j (by omega)).trans unchanged
  · intro j hj
    exact (reg j hj).trans (congrFun gr _)

end NLARootAssemblyBasisWrite
end
