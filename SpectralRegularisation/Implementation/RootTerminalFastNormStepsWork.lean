module

public import SpectralRegularisation.Implementation.RootTerminalFastNormCalibrationWork

@[expose] public section

/-! A fixed register-only binary search for the dyadic square-root scale.
The search stores one squared power at a time and only uses exact RAM arithmetic. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
namespace NLARootTerminalFastNorm
open DeterministicSpectralRegularisation

def searchProgram : Program := [
  .literal 6 1 1, .literal 7 2 2, .copy 1 6 3, .branchLT 0 6 4 5,
  .div 2 6 0 6, .copy 2 0 6,
  .mul 5 1 7 7, .mul 5 5 5 8, .branchLT 2 5 16 9, .copy 3 7 10,
  .mul 4 3 3 11, .mul 5 1 4 12, .mul 5 5 5 13, .branchLT 2 5 15 14,
  .copy 3 4 10, .mul 1 1 3 6,
  .branchLT 0 6 18 17, .mul 1 1 7 19, .div 1 6 1 19, .halt]

structure SearchFrame (s f : MachineState) : Prop where
  same_mem : f.memory=s.memory
  same_indices : f.indices=s.indices
  same_real : ∀ i, i≠1 → i≠3 → i≠4 → i≠5 → f.registers i=s.registers i

theorem SearchFrame.trans {s u v : MachineState} (h : SearchFrame s u) (g : SearchFrame u v) :
    SearchFrame s v :=
  ⟨g.same_mem.trans h.same_mem,g.same_indices.trans h.same_indices,
   fun i h1 h3 h4 h5=>(g.same_real i h1 h3 h4 h5).trans (h.same_real i h1 h3 h4 h5)⟩

theorem SearchFrame.refl (s : MachineState) : SearchFrame s s := ⟨rfl,rfl,fun _ _ _ _ _=>rfl⟩

theorem exponent_slot (a d : ℝ) (k : ℕ) (hit : 4*d^2≤a)
    (bound : a<d^2*NLAIndividualReferenceSelectorPowerMath.powerValue k) :
    ∃ j<k, d^2*NLAIndividualReferenceSelectorPowerMath.powerValue j≤a ∧
      a<d^2*NLAIndividualReferenceSelectorPowerMath.powerValue (j+1) := by
  induction k with
  | zero =>
    rw [NLAIndividualReferenceSelectorPowerMath.powerValue_zero] at bound
    linarith
  | succ k ih =>
    by_cases take : d^2*NLAIndividualReferenceSelectorPowerMath.powerValue k ≤ a
    · exact ⟨k,Nat.lt_succ_self _,take,bound⟩
    · obtain ⟨j,hj,lo,hi⟩:=ih (lt_of_not_ge take)
      exact ⟨j,Nat.lt_succ_of_lt hj,lo,hi⟩

theorem outer_enter (s : MachineState) (pc : s.pc=6) (two : s.registers 7=2)
    (hit : 4*(s.registers 1)^2≤s.registers 2) :
    ∃ f, execute searchProgram 4 s=some f ∧ f.pc=10 ∧ f.registers 3=2 ∧
      f.registers 1=s.registers 1 ∧ SearchFrame s f := by
  let tmp:=Function.update s.registers 5 ((s.registers 1*2)*(s.registers 1*2))
  let t:={s with pc:=10,registers:=Function.update tmp 3 2}
  have guard : ¬s.registers 2 < s.registers 1*2*(s.registers 1*2) := by nlinarith only [hit]
  refine ⟨t,?_,rfl,?_,?_,rfl,rfl,?_⟩
  · simp [searchProgram,execute,step,pc,t,tmp,two,guard,Function.update_idem]
  · simp [t,tmp]
  · simp [t,tmp]
  · intro i h1 h3 h4 h5; simp [t,tmp,Function.update_of_ne,h3,h5]

theorem outer_leave (s : MachineState) (pc : s.pc=6) (two : s.registers 7=2)
    (stop : s.registers 2<4*(s.registers 1)^2) :
    ∃ f, execute searchProgram 3 s=some f ∧ f.pc=16 ∧
      f.registers 1=s.registers 1 ∧ SearchFrame s f := by
  let t:={s with pc:=16,registers:=Function.update s.registers 5 ((s.registers 1*2)*(s.registers 1*2))}
  have guard : s.registers 2 < s.registers 1*2*(s.registers 1*2) := by nlinarith only [stop]
  refine ⟨t,?_,rfl,?_,rfl,rfl,?_⟩
  · simp [searchProgram,execute,step,pc,t,two,guard,Function.update_idem]
  · simp [t]
  · intro i h1 h3 h4 h5; simp [t,Function.update_of_ne,h5]

theorem inner_double (s : MachineState) (pc : s.pc=10)
    (hit : (s.registers 1*(s.registers 3)^2)^2 ≤ s.registers 2) :
    ∃ f, execute searchProgram 5 s=some f ∧ f.pc=10 ∧ f.registers 3=(s.registers 3)^2 ∧
      f.registers 1=s.registers 1 ∧ SearchFrame s f := by
  let q:=s.registers 3*s.registers 3
  let y:=s.registers 1*q
  let t:={s with pc:=10,registers:=Function.update (Function.update
    (Function.update s.registers 4 q) 5 (y*y)) 3 q}
  have guard : ¬s.registers 2< y*y := by simpa [y,q,pow_two] using not_lt.mpr hit
  refine ⟨t,?_,rfl,?_,?_,rfl,rfl,?_⟩
  · simp [searchProgram,execute,step,pc,t,y,q,guard,Function.update_idem] at *
  · simp [t,q,pow_two]
  · simp [t]
  · intro i h1 h3 h4 h5; simp [t,Function.update_of_ne,h3,h4,h5]

theorem inner_commit (s : MachineState) (pc : s.pc=10)
    (stop : s.registers 2 < (s.registers 1*(s.registers 3)^2)^2) :
    ∃ f, execute searchProgram 5 s=some f ∧ f.pc=6 ∧ f.registers 1=s.registers 1*s.registers 3 ∧
      SearchFrame s f := by
  let q:=s.registers 3*s.registers 3
  let y:=s.registers 1*q
  let t:={s with pc:=6,registers:=Function.update (Function.update
    (Function.update s.registers 4 q) 5 (y*y)) 1 (s.registers 1*s.registers 3)}
  have guard : s.registers 2<y*y := by simpa [y,q,pow_two] using stop
  refine ⟨t,?_,rfl,?_,rfl,rfl,?_⟩
  · simp [searchProgram,execute,step,pc,t,y,q,guard,Function.update_idem] at *
  · simp [t]
  · intro i h1 h3 h4 h5; simp [t,Function.update_of_ne,h1,h4,h5]

#print axioms outer_enter
#print axioms inner_commit
end NLARootTerminalFastNorm
end
