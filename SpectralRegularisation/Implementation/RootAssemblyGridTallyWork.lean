module


public import SpectralRegularisation.Implementation.RootAssemblyCountedScanWork
public import SpectralRegularisation.Implementation.RootAssemblyGridRectangleWork
public import SpectralRegularisation.Implementation.RootAssemblyGridRecordWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridTest
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
open scoped Classical

def deltaScore (col : Bool) (mem : ℕ→ℝ) (p : ℕ) (x y : ℝ) : ℝ :=
  if mem p≤x ∧ x≤mem (p+1) ∧ (col=false ∨ (mem (p+2)≤y ∧ y≤mem (p+3))) then mem (p+4) else 0

def scanBody (col : Bool) := sequenceProgram recordProgram (rectangle col)

theorem one_record (col : Bool) (s : MachineState) (one : s.indices 14=1) :
    ∃ t f,execute (scanBody col) t {s with pc:=0}=some f ∧ Halted (scanBody col) f ∧ t≤17 ∧
      f.indices=(loaded s).indices ∧ f.memory=s.memory ∧
      f.registers 0=s.registers 0+deltaScore col s.memory (s.indices 15) (s.registers 8) (s.registers 9) ∧
      ∀ j,6≤j → f.registers j=s.registers j := by
  classical
  obtain ⟨er,hr⟩:=read_record s one
  obtain ⟨t,f,ec,hc,ct,fi,fm,score,rest⟩:=rectangle_check col (loaded s)
  have ex:=execute_sequence recordProgram (rectangle col) {s with pc:=0} (loaded s) f 11 t er hr ec
  refine ⟨11+1+t,_,ex,halted_sequence _ _ _ hc,by omega,fi,fm,?_,?_⟩
  · obtain ⟨r,r1,r2,r3,r4,r5⟩:=read_registers s
    have r0:=r 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    have r8:=r 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    have r9:=r 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    change f.registers 0=_
    simpa only [passes,horizontal,vertical,deltaScore,r0,r1,r2,r3,r4,r5,r8,r9,and_assoc] using score
  · intro j hj
    exact (rest j (by omega)).trans ((read_registers s).1 j (by omega) (by omega) (by omega) (by omega) (by omega))

def scorePrefix (col : Bool) (mem : ℕ→ℝ) (base : ℕ) (x y : ℝ) : ℕ→ℝ
  | 0 => 0
  | i+1 => scorePrefix col mem base x y i+deltaScore col mem (base+5*i) x y

structure Cursor (col : Bool) (s : MachineState) (base i : ℕ) (f : MachineState) : Prop where
  ctr : f.indices 10=i
  ptr : f.indices 15=base+5*i
  indices : ∀ j,j≠10 → j≠15 → f.indices j=s.indices j
  reals : ∀ j,6≤j → f.registers j=s.registers j
  mem : f.memory=s.memory
  value : f.registers 0=s.registers 0+scorePrefix col s.memory base (s.registers 8) (s.registers 9) i

def tally (col : Bool) := NLARootAssemblyCountedScan.loopCode 10 11 (scanBody col)

theorem tally_run (col : Bool) (s : MachineState) (base N : ℕ) (ctr : s.indices 10=0)
    (bound : s.indices 11=N) (one : s.indices 14=1) (ptr : s.indices 15=base) :
    ∃ t f,execute (tally col) t {s with pc:=0}=some f ∧ Halted (tally col) f ∧ t≤N*19+1 ∧
      Cursor col s base N f := by
  apply NLARootAssemblyCountedScan.bounded 10 11 N 17 (scanBody col) (Cursor col s base) (left:=N) (i:=0)
  · intro i f pc h;exact ⟨h.ctr,h.ptr,h.indices,h.reals,h.mem,h.value⟩
  · intro i f h; exact ⟨h.ctr,(h.indices 11 (by decide) (by decide)).trans bound⟩
  · intro i f hi h
    obtain ⟨t,g,ex,hg,ct,idx,mem,score,regs⟩:=one_record col f ((h.indices 14 (by decide) (by decide)).trans one)
    refine ⟨t,g,ex,hg,ct,?_,?_,?_,?_,mem.trans h.mem,?_⟩
    · simp [idx,loaded,h.ctr]
    · simp [idx,loaded,h.ptr,Nat.mul_succ,Nat.add_assoc]
    · intro j a b
      simpa only [idx,loaded,Function.update_of_ne a,Function.update_of_ne b] using h.indices j a b
    · intro j hj;exact (regs j hj).trans (h.reals j hj)
    · rw [score,h.value,h.mem,h.ptr,h.reals 8 (by decide),h.reals 9 (by decide),scorePrefix,add_assoc]
  · simp
  · exact ⟨ctr,by simpa using ptr,fun _ _ _=>rfl,fun _ _=>rfl,rfl,by simp [scorePrefix]⟩

end NLARootAssemblyGridTest
end
