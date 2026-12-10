module


public import SpectralRegularisation.Implementation.RootAssemblyBasisFileMultiplyWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixAxpyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisFile
open DeterministicSpectralRegularisation NLARootAssemblyBasisWrite NLAMatrixMemoryRefinement NLABalancedRecoveryStageSequence

def setReal (c:ℚ):Program:=[.literal 8 c 1,.halt]
def setState (c:ℚ) (s:MachineState):MachineState:={s with pc:=1,registers:=Function.update s.registers 8 (c:ℝ)}
def addScaled (c:ℚ) (a d:Cell):=sequenceProgram (setReal c) (addAt (key a) (key d))
def scaledSum {n:ℕ} (c:ℚ) (a d:Cell) (M:File n):File n:=
  Function.update M d (M d+((c:ℝ):ℂ) • M a)

theorem disjoint_room {n base:ℕ} {s:MachineState} (layout:Layout n base s) (a d:Cell) (ne:a≠d):
    s.indices (key a)+2*(s.indices 150082*s.indices 150082)≤s.indices (key d) ∨
      s.indices (key d)+2*(s.indices 150082*s.indices 150082)≤s.indices (key a):=by
  rcases lt_or_gt_of_ne ne with ad|da
  · exact Or.inl (ordered_room layout a d ad)
  · exact Or.inr (ordered_room layout d a da)

theorem add_scaled_runs (n base:ℕ) (c:ℚ) (a d:Cell) (ne:a≠d):
    Runs n base (addScaled c a d) (18*(n*n)+5*n+18) (scaledSum c a d):=by
  intro s setup
  have hn:=setup.dimension
  subst n
  let n:=s.indices 150082
  let g:=setState c s
  have entered:execute (setReal c) 1 {s with pc:=0}=some g:=by simp [g,setState,setReal,execute,step]
  have halted:Halted (setReal c) g:=rfl
  have cfg:Layout n base g:=⟨setup.dimension,setup.pointers⟩
  have real:g.registers 8=(c:ℝ):=by simp [g,setState]
  obtain ⟨t,f,ex,hf,time,value,frame,idx,reg⟩:=add_at (key a) (key d) g
    (le_trans (by decide : 47200≤60600) (key_high a))
    (le_trans (by decide : 47200≤60600) (key_high d)) (disjoint_room cfg a d ne)
  have both:=execute_sequence (setReal c) (addAt (key a) (key d)) {s with pc:=0} g f _ _ entered halted ex
  simp only [cfg.dimension,cfg.pointers,real] at value frame time
  obtain ⟨file,external⟩:=one_write s f d _ value frame
  refine ⟨_,_,both,halted_sequence _ _ _ hf,by dsimp only [n] at time;omega,file,external,fun i hi=>idx i (by omega),?_⟩
  intro i hi
  have keep:g.registers i=s.registers i:=by simp [g,setState,Function.update_of_ne (by omega : i≠8)]
  exact (reg i (by omega)).trans keep

def prepareRight:=sequenceProgram (multiply 0 10 11) (sequenceProgram (addScaled 1 0 11) (addScaled 1 2 11))
def rightValue {n:ℕ}:File n→File n:=(scaledSum 1 2 11 ∘ scaledSum 1 0 11) ∘ times 0 10 11

theorem prepare_right_runs (n base:ℕ) :
    Runs n base prepareRight ((50*(n+1)^3+7)+1+((18*(n*n)+5*n+18)+1+(18*(n*n)+5*n+18))) rightValue:=
  compose (multiply_runs n base 0 10 11 (by decide) (by decide))
    (compose (add_scaled_runs n base 1 0 11 (by decide)) (add_scaled_runs n base 1 2 11 (by decide)))

theorem prepared_right_value {n:ℕ} (M:File n):rightValue M 11=M 0+M 2+M 0*M 10:=by
  simp [rightValue,scaledSum,times,Function.update_apply,add_comm,add_assoc,add_left_comm]

end NLARootAssemblyBasisFile
end
