module


public import SpectralRegularisation.Implementation.RootAssemblyStoredChildWork
public import SpectralRegularisation.Implementation.RootAssemblyStridedFrameWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyChildCrop
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLAMatrixMemoryRefinement NLAStridedRowCopyProgram NLAStridedRowCopyData
  NLARootAssemblyPhysicalChild NLARootAssemblyStridedFrame

def packet (n frontier : ℕ) : ℕ := frontier+2*n

def sourceStart (n m src : ℕ) : ℕ := src+2*(m*n+m)

def assignments : List Assignment := [
  .literal 150080 0,.literal 150081 2,.add 150082 0 150080,.add 150083 114013 150080,
  .sub 150084 150082 150083,.mul 150085 150084 150082,.add 150085 150085 150084,
  .mul 150085 150081 150085,.add 15 91065 150085,.mul 150086 150081 150082,
  .add 150087 31 150086,.add 150088 150087 150081,.add 16 150088 150080,
  .add 0 150083 150080,.add 1 150083 150080,.add 2 150082 150080,.add 3 150083 150080]

def cropProgram : Program := sequenceProgram (program assignments) rowCopyProgram

theorem args (s : MachineState) (n m : ℕ) (hm : m≤n)
    (nn : s.indices 0=n) (dd : s.indices 114013=n-m) :
    let g:=run assignments {s with pc:=0}
    g.indices 0=n-m ∧ g.indices 1=n-m ∧ g.indices 2=n ∧ g.indices 3=n-m ∧
    g.indices 15=sourceStart n m (s.indices 91065) ∧
    g.indices 16=packet n (s.indices 31)+2 ∧ g.indices 150087=packet n (s.indices 31) ∧
    g.indices 150088=packet n (s.indices 31)+2 ∧ g.indices 150083=n-m := by
  have eq : n-(n-m)=m := by omega
  simp [assignments,run,applyAssignment,destination,value,nn,dd,eq,sourceStart,packet]

theorem separate (n m src frontier : ℕ) (hm : m≤n) (hf : src+2*(n*n)≤frontier) :
    sourceStart n m src+(n-m)*(2*n)≤packet n frontier+2 := by
  have eq : m+(n-m)=n := by omega
  have id : sourceStart n m src+(n-m)*(2*n)=src+2*((m+(n-m))*n)+2*m := by unfold sourceStart;ring
  rw [id,eq]
  unfold packet;omega

theorem matrix_copied (n m src dst : ℕ) (old new : ℕ→ℝ)
    (cp : Copied old new n (n-m) (sourceStart n m src) dst (n-m) (n-m)) :
    readMatrix new dst (n-m)=(readMatrix old src n).submatrix (trailing n m) (trailing n m) := by
  ext i j : 1
  rw [NLARootSeedDualRowsMeaning.readMatrix_entry]
  change _=readMatrix old src n (trailing n m i) (trailing n m j)
  rw [NLARootSeedDualRowsMeaning.readMatrix_entry]
  have h (u : ℕ) (hu : u≤1) :
      new (dst+2*(i.val*(n-m)+j.val)+u)=old (src+2*((m+i.val)*n+(m+j.val))+u) := by
    have cj:=j.isLt
    have e:=cp i.val i.isLt (2*j.val+u) (by omega)
    convert e using 2 <;> (try unfold sourceStart) <;> ring
  apply Complex.ext
  · change new (dst+2*(i.val*(n-m)+j.val))=old (src+2*((m+i.val)*n+(m+j.val)))
    simpa only [Nat.add_zero] using h 0 (by decide)
  · change new (dst+2*(i.val*(n-m)+j.val)+1)=old (src+2*((m+i.val)*n+(m+j.val))+1)
    exact h 1 (by decide)

structure Result (n m : ℕ) (s o : MachineState) : Prop where
  pointer : o.indices 150087=packet n (s.indices 31)
  matrix_pointer : o.indices 150088=packet n (s.indices 31)+2
  dimension : o.indices 150083=n-m
  matrix : readMatrix o.memory (packet n (s.indices 31)+2) (n-m)=
    (readMatrix s.memory (s.indices 91065) n).submatrix (trailing n m) (trailing n m)
  frame : ∀ a,a<packet n (s.indices 31)+2 ∨ packet n (s.indices 31)+2+2*((n-m)*(n-m))≤a →
    o.memory a=s.memory a
  delta : o.registers 90000=s.registers 90000

theorem crop (n m : ℕ) (s : MachineState) (hm : m≤n) (nn : s.indices 0=n) (dd : s.indices 114013=n-m)
    (endOK : s.indices 91065+2*(n*n)≤s.indices 31) :
    ∃ t o,execute cropProgram t {s with pc:=0}=some o ∧ Halted cropProgram o ∧
      t≤(n-m)*(12*(n-m)+16)+43 ∧ Result n m s o := by
  let g:=run assignments {s with pc:=0}
  have ea:=program_correct assignments {s with pc:=0} rfl
  obtain ⟨a,b,c,d,e,f,p,q,k⟩:=args s n m hm nn dd
  obtain ⟨t,o,ex,hlt,cost,cp,frame,idx,reg⟩:=exact_copy (n-m) (n-m) n (n-m)
    (sourceStart n m (s.indices 91065)) (packet n (s.indices 31)+2) {g with pc:=0}
    rfl a b c d e f (by omega) le_rfl (Or.inl (separate _ _ _ _ hm endOK))
  have em:=execute_sequence (program assignments) rowCopyProgram {s with pc:=0} g o _ _ ea.1 ea.2.1 ex
  have memory : g.memory=s.memory := run_memory assignments {s with pc:=0}
  refine ⟨_,_,em,halted_sequence _ _ _ hlt,?_,(idx 150087 (by decide)).trans p,
    (idx 150088 (by decide)).trans q,(idx 150083 (by decide)).trans k,?_,?_,?_⟩
  · change 17+1+t≤_;omega
  · apply matrix_copied
    change Copied s.memory o.memory _ _ _ _ _ _
    change Copied g.memory o.memory _ _ _ _ _ _ at cp
    rwa [memory] at cp
  · intro x hx
    apply Eq.trans (frame x ?_) (congrFun memory x)
    intro i hi
    rcases hx with hx|hx
    · left;omega
    · right
      have bound : (i+1)*(2*(n-m))≤(n-m)*(2*(n-m)) := Nat.mul_le_mul_right _ (by omega)
      nlinarith only [hx,bound]
  · exact (reg 90000 (by decide)).trans (congrFun (run_reals assignments {s with pc:=0}) 90000)

end NLARootAssemblyChildCrop
end
