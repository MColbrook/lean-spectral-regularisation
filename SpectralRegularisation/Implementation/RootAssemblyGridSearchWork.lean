module


public import SpectralRegularisation.Implementation.RootAssemblyGridRoundWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridSelect
open DeterministicSpectralRegularisation NLARootAssemblyGridTest

def atPoint (col : Bool) (s : MachineState) (p : ℝ) :=
  scorePrefix col s.memory (s.indices 16) (if col then s.registers 8 else p)
    (if col then p else s.registers 9) (s.indices 11)

def point (col : Bool) (s : MachineState) (i : ℕ) := s.registers (candidate col)+(i:ℝ)

def Good (col : Bool) (s : MachineState) (i : ℕ) := atPoint col s (point col s i)<s.registers 12

structure SoFar (col : Bool) (s : MachineState) (i : ℕ) (f : MachineState) : Prop where
  ctr : f.indices 20=i
  indices : ∀ j,j≠10 → j≠15 → j≠20 → f.indices j=s.indices j
  reals : ∀ j,6≤j → j≠13 → j≠candidate col → f.registers j=s.registers j
  mem : f.memory=s.memory
  current : f.registers (candidate col)=point col s i
  seen : (∃ j : ℕ, j < i ∧ Good col s j) → ∃ j : ℕ, j < i ∧ Good col s j ∧ f.registers 13=point col s j

theorem measure_point {col : Bool} {s f : MachineState} {i : ℕ} (h : SoFar col s i f) :
    measured col f=atPoint col s (point col s i) := by
  simp only [measured,atPoint,h.mem,h.indices 16 (by decide) (by decide) (by decide),
    h.indices 11 (by decide) (by decide) (by decide)]
  cases col with
  | false =>
    change scorePrefix false _ _ (f.registers 8) (f.registers 9) _=scorePrefix false _ _ (point false s i) (s.registers 9) _
    rw [←h.current,h.reals 9 (by decide) (by decide) (by decide)]
    rfl
  | true =>
    change scorePrefix true _ _ (f.registers 8) (f.registers 9) _=scorePrefix true _ _ (s.registers 8) (point true s i) _
    rw [←h.current,h.reals 8 (by decide) (by decide) (by decide)]
    rfl

theorem amend {col : Bool} {s f g : MachineState} {i : ℕ} (h : SoFar col s i f)
    (r : Round col f g) (unit : s.registers 14=1) : SoFar col s (i+1) g := by
  have n12 : (12:ℕ)≠candidate col:=by cases col <;> decide
  have n14 : (14:ℕ)≠candidate col:=by cases col <;> decide
  have eqGood : (measured col f<f.registers 12) ↔ Good col s i := by
    rw [measure_point h,h.reals 12 (by decide) (by decide) n12];rfl
  refine ⟨r.count.trans (by rw [h.ctr]),fun j a b d=>(r.indices j a b d).trans (h.indices j a b d),
    fun j a b d=>(r.reals j a b d).trans (h.reals j a b d),r.mem.trans h.mem,?_,?_⟩
  · rw [r.next,h.current,h.reals 14 (by decide) (by decide) n14,unit]
    simp [point,add_assoc]
  · intro ⟨j,hj,hgj⟩
    by_cases gi : Good col s i
    · exact ⟨i,by omega,gi,r.best.trans (by rw [if_pos (eqGood.mpr gi),h.current])⟩
    · have lt : j < i := by by_contra! hji;exact gi ((show j=i by omega) ▸ hgj)
      obtain ⟨k,hk,hgk,hf⟩:=h.seen ⟨j,lt,hgj⟩
      exact ⟨k,by omega,hgk,r.best.trans (by rw [if_neg (fun u=>gi (eqGood.mp u)),hf])⟩

def selectProgram (col : Bool) := NLARootAssemblyCountedScan.loopCode 20 21 (roundProgram col)

theorem select_run (col : Bool) (s : MachineState) (unit : s.registers 14=1)
    (one : s.indices 14=1) (zero : s.indices 20=0) :
    ∃ t f,execute (selectProgram col) t {s with pc:=0}=some f ∧ Halted (selectProgram col) f ∧
      t≤s.indices 21*(19*s.indices 11+12)+1 ∧ SoFar col s (s.indices 21) f := by
  apply NLARootAssemblyCountedScan.bounded 20 21 (s.indices 21) (19*s.indices 11+10) (roundProgram col)
    (SoFar col s) (left:=s.indices 21) (i:=0)
  · intro i f pc h; exact ⟨h.ctr,h.indices,h.reals,h.mem,h.current,h.seen⟩
  · intro i f h; exact ⟨h.ctr,h.indices 21 (by decide) (by decide) (by decide)⟩
  · intro i f hi h
    obtain ⟨t,g,ex,hg,ct,r⟩:=round_run col f ((h.indices 14 (by decide) (by decide) (by decide)).trans one)
    rw [h.indices 11 (by decide) (by decide) (by decide)] at ct
    exact ⟨t,g,ex,hg,ct,amend h r unit⟩
  · simp
  · exact ⟨zero,fun _ _ _ _=>rfl,fun _ _ _ _=>rfl,rfl,by simp [point],by simp⟩

end NLARootAssemblyGridSelect
end
