module

public import SpectralRegularisation.Implementation.RootBatchWideRegisterSimulationWork
public import SpectralRegularisation.Implementation.RootGuardSelectorParametersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LaneGuard
open DeterministicSpectralRegularisation NLARootPrivateRegisters NLABalancedRecoveryStageSequence
def savedOne (k i:ℕ)(s:MachineState):MachineState:=
  {s with
    pc:=3
    registers:=Function.update s.registers k (s.registers i)
    indices:=Function.update (Function.update s.indices k 0) (k+1) (s.indices i)}
def saveOne (k i:ℕ):Program:=[.copy k i 1,.indexLiteral k 0 2,.indexAdd (k+1) i k 3,.halt]
def releasedOne (k i:ℕ)(s:MachineState):MachineState:=
  {s with
    pc:=2
    registers:=Function.update s.registers i (s.registers k)
    indices:=Function.update s.indices i (s.indices (k+1)+s.indices k)}
def releaseOne (k i:ℕ):Program:=[.copy i k 1,.indexAdd i (k+1) k 2,.halt]
theorem save_one (k i:ℕ)(lo:i<k)(s:MachineState):
    execute (saveOne k i) 3 {s with pc:=0}=some (savedOne k i s) ∧ Halted (saveOne k i) (savedOne k i s):=by
  have a:i≠k:=by omega
  simp [execute,step,Halted,saveOne,savedOne,Function.update_apply,a]
theorem release_one (k i:ℕ)(s:MachineState):
    execute (releaseOne k i) 2 {s with pc:=0}=some (releasedOne k i s) ∧ Halted (releaseOne k i) (releasedOne k i s):=by
  simp [execute,step,Halted,releaseOne,releasedOne]
theorem start_saved_one (k i:ℕ)(s:MachineState):
    overlay k (savedOne k i s) {s with pc:=0}={savedOne k i s with pc:=0}:=by
  have eqR:merge k s.registers (savedOne k i s).registers=(savedOne k i s).registers:=by
    funext j;by_cases h:j<k
    · have a:j≠k:=by omega
      simp [merge,h,savedOne,Function.update_apply,a]
    · simp [merge,h]
  have eqN:merge k s.indices (savedOne k i s).indices=(savedOne k i s).indices:=by
    funext j;by_cases h:j<k
    · have a:j≠k:=by omega
      have b:j≠k+1:=by omega
      simp [merge,h,savedOne,Function.update_apply,a,b]
    · simp [merge,h]
  simp only [overlay,eqR,eqN];rfl
def protectedOne (body:Program)(i:ℕ):Program:=
  let k:=bound body+220001
  sequenceProgram (sequenceProgram (saveOne k i) body) (releaseOne k i)
theorem protect_one {body:Program}{s b:MachineState}{t:ℕ}(ex:execute body t {s with pc:=0}=some b)(hb:Halted body b)(i:ℕ)(room:i<220000):
    ∃ f,execute (protectedOne body i) (t+7) {s with pc:=0}=some f ∧ Halted (protectedOne body i) f ∧ f.memory=b.memory ∧
      (∀ j,j<220000 → f.indices j=if j=i then s.indices j else b.indices j) ∧
      (∀ j,j<220000 → f.registers j=if j=i then s.registers j else b.registers j):=by
  let k:=bound body+220001
  have gt:220000<k:=by dsimp [k];omega
  let a:=savedOne k i s
  let c:=overlay k a b
  have trace:=execute_wide body k (by dsimp [k];omega) t {s with pc:=0} a
  rw [ex,Option.map_some,start_saved_one] at trace
  obtain ⟨es,hs⟩:=save_one k i (by omega) s
  have ec:=execute_sequence (saveOne k i) body {s with pc:=0} a c 3 t es hs trace
  have hc:=halted_sequence (saveOne k i) body c (show Halted body c from hb)
  let m:=relocateState (saveOne k i).length c
  obtain ⟨er,hr⟩:=release_one k i m
  have go:=execute_sequence (sequenceProgram (saveOne k i) body) (releaseOne k i) {s with pc:=0} m (releasedOne k i m) (3+1+t) 2 ec hc er
  refine ⟨_,by rw [show t+7=3+1+t+1+2 by omega];exact go,halted_sequence _ _ _ hr,rfl,?_,?_⟩
  · intro j small
    have low:j<k:=by omega
    by_cases ji:j=i
    · subst j;simp [relocateState,releasedOne,m,c,overlay,merge,a,savedOne,Function.update_apply]
    · simp [relocateState,releasedOne,m,c,overlay,merge,a,savedOne,Function.update_apply,low,ji]
  · intro j small
    have low:j<k:=by omega
    by_cases ji:j=i
    · subst j;simp [relocateState,releasedOne,m,c,overlay,merge,a,savedOne,Function.update_apply]
    · simp [relocateState,releasedOne,m,c,overlay,merge,a,savedOne,Function.update_apply,low,ji]
end NLARootBatch.LaneGuard
end
