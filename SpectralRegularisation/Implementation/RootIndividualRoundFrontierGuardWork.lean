module

public import SpectralRegularisation.Implementation.RootGuardSelectorParametersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualFrontier
open DeterministicSpectralRegularisation NLARootPrivateRegisters NLABalancedRecoveryStageSequence

def saveCode (k : ℕ) : Program := [.indexLiteral k 0 1,.indexAdd (k+1) 31 k 2,.halt]
def saved (k : ℕ) (s : MachineState) : MachineState :=
  {s with pc:=2,indices:=Function.update (Function.update s.indices k 0) (k+1) (s.indices 31)}
def restoreCode (k : ℕ) : Program := [.indexAdd 31 (k+1) k 1,.halt]
def restored (k : ℕ) (s : MachineState) : MachineState :=
  {s with pc:=1,indices:=Function.update s.indices 31 (s.indices (k+1)+s.indices k)}
def guarded (p : Program) : Program :=
  sequenceProgram (sequenceProgram (saveCode (bound p)) p) (restoreCode (bound p))

/-- Preserve the allocation frontier of the input when a look-ahead scan
writes temporary tables. Its dispatch word and other low registers survive. -/
theorem guarded_run (p : Program) (s b : MachineState) (t : ℕ)
    (ex : execute p t {s with pc:=0}=some b) (hh : Halted p b) :
    ∃ f, execute (guarded p) (2+1+t+1+1) {s with pc:=0}=some f ∧ Halted (guarded p) f ∧
      f.memory=b.memory ∧ f.indices 31=s.indices 31 ∧
      (∀ i≤140000,i≠31 → f.indices i=b.indices i) ∧
      ∀ i≤140000,f.registers i=b.registers i := by
  let k:=bound p
  have hk : 140000<k:=by unfold k bound; omega
  let a:=saved k s
  let c:=overlay k a b
  have mergeIx : merge k s.indices a.indices=a.indices := by
    funext j
    by_cases hj : j<k
    · simp [merge,a,saved,Function.update_apply,hj,show j≠k by omega,show j≠k+1 by omega]
    · simp [merge,hj]
  have mergeR : merge k s.registers a.registers=a.registers := by
    funext j; by_cases hj : j<k <;> simp [merge,hj,a,saved]
  have start : overlay k a {s with pc:=0}={a with pc:=0} := by
    simp only [overlay,mergeIx,mergeR]; rfl
  have e:=execute_overlay p t {s with pc:=0} a
  rw [ex,Option.map_some,start] at e
  have hc : Halted p c:=hh
  have es : execute (saveCode k) 2 {s with pc:=0}=some a := by
    simp [execute,step,saveCode,a,saved,Function.update_apply,show (31:ℕ)≠k by omega]
  have hs : Halted (saveCode k) a := by simp [Halted,saveCode,a,saved]
  have first:=execute_sequence _ _ _ _ _ _ _ es hs e
  have hf:=halted_sequence (saveCode k) p c hc
  let mid:=relocateState (saveCode k).length c
  have er : execute (restoreCode k) 1 {mid with pc:=0}=some (restored k mid) := by
    simp [execute,step,restoreCode,restored]
  have hr : Halted (restoreCode k) (restored k mid) := by simp [Halted,restoreCode,restored]
  have both:=execute_sequence _ _ _ _ _ _ _ first hf er
  have halt:=halted_sequence (sequenceProgram (saveCode k) p) (restoreCode k) _ hr
  refine ⟨_,both,halt,rfl,?_,?_,?_⟩
  · simp [relocateState,restored,mid,c,overlay,merge,a,saved,Function.update_apply]
  · intro i hi ne
    simp [relocateState,restored,mid,c,overlay,merge,Function.update_apply,ne,show i<k by omega]
  · intro i hi
    simp [relocateState,restored,mid,c,overlay,merge,show i<k by omega]

end NLARootIndividualFrontier
end
