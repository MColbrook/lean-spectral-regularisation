module

public import SpectralRegularisation.Implementation.RootBatchPenaltyHistoryLoopWork
public import SpectralRegularisation.Implementation.RootDirectPenaltyCoefficientStateWork

@[expose] public section

/-! Derive the pending-record pointers, record count, stride, and the
phase multiplier from the retained input words. The two real running
accumulators are initialized to zero by instructions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLARootBatch.Log NLABalancedRecoveryStageSequence NLARootLocalStagePotential
  NLANaturalIndexCode

def historyArgs : List Assignment := [.literal 131108 0,.literal 131109 2,.literal 131115 6,
  .add 131100 130800 131108,.add 131110 130801 131108,.add 131111 131108 131108,
  .add 131119 130802 131108,.add 131112 130805 131108,.add 131113 130806 131108,
  .mul 131114 131115 131100,.add 131114 131114 131109]
def startWeight : Program := [
  .literal 131120 0 1,.literal 131121 0 2,.indexToReal 131145 131100 3,.indexToReal 131146 91010 4,
  .mul 131145 131145 131145 5,.mul 131145 131145 131146 6,.literal 131147 33554432 7,
  .mul 131145 131145 131147 8,.mul 131145 131145 106180 9,.mul 131146 90000 90000 10,
  .div 131144 131145 131146 11,.halt]
def initialHistory := sequenceProgram (program historyArgs) startWeight

def weightReady (s : MachineState) : MachineState :=
  let n:=(s.indices 131100:ℝ)
  let L:=(s.indices 91010:ℝ)
  let δ:=s.registers 90000
  let r:=s.registers 106180
  let x:=n*n*L*33554432*r
  NLARootDirectPenaltyCoefficient.snapshot s 11 []
    [(131120,0),(131121,0),(131145,n),(131146,L),(131145,n*n),(131145,n*n*L),
     (131147,33554432),(131145,n*n*L*33554432),(131145,x),(131146,δ*δ),(131144,x/(δ*δ))]

theorem history_setup (p : Parameters) (s : MachineState) (pc : s.pc=0) (n : s.indices 130800=p.n)
    (level : s.indices 91010=p.L) (delta : s.registers 90000=p.delta) (radius : s.registers 106180=p.radius) :
    ∃ f,execute initialHistory 23 s=some f ∧ Halted initialHistory f ∧ f.memory=s.memory ∧
      f.indices 131100=p.n ∧ f.indices 131110=s.indices 130801 ∧ f.indices 131119=s.indices 130802 ∧
      f.indices 131111=0 ∧ f.indices 131114=6*f.indices 131100+2 ∧
      f.indices 131112=s.indices 130805 ∧ f.indices 131113=s.indices 130806 ∧
      csum f=0 ∧ f.registers 131144=2*nu p*p.radius ∧
      (∀ i,(i<131100 ∨ 131119 < i) → f.indices i=s.indices i) ∧
      (∀ i,(i<131120 ∨ (131121 < i ∧ i<131144) ∨ 131147 < i) → f.registers i=s.registers i) := by
  let m:=run historyArgs s
  let b:={m with pc:=0}
  have idx:=program_correct historyArgs s pc
  have re : m.registers=s.registers:=run_reals historyArgs s
  have mem : m.memory=s.memory:=run_memory historyArgs s
  have ni (i : ℕ) (hi : i<131100 ∨ 131119 < i) : b.indices i=s.indices i:=by
    change (run historyArgs s).indices i=s.indices i
    apply run_index_outside;intro a ha
    have ne : i∉historyArgs.map destination:=by simp [historyArgs,destination];omega
    exact fun eq=>ne (List.mem_map.mpr ⟨a,ha,eq.symm⟩)
  have dn : b.indices 131100=p.n:=by simp [b,m,historyArgs,run,applyAssignment,destination,value,Function.update,n]
  have dd : b.registers 90000≠0:=by rw [show b.registers=s.registers from re,delta];exact ne_of_gt p.delta_positive
  have sq : b.registers 90000*b.registers 90000≠0:=mul_ne_zero dd dd
  have ex : execute startWeight 11 b=some (weightReady b):=by
    simp [execute,step,startWeight,weightReady,NLARootDirectPenaltyCoefficient.snapshot,NLARootDirectPenaltyCoefficient.updates,b,sq]
  have h : Halted startWeight (weightReady b):=rfl
  have all:=execute_sequence (program historyArgs) startWeight s m (weightReady b) 11 11 idx.1 idx.2.1 ex
  have endH:=halted_sequence (program historyArgs) startWeight _ h
  let f:=relocateState (program historyArgs).length (weightReady b)
  have ie (i : ℕ) : f.indices i=b.indices i:=rfl
  have sz (i : ℕ) (hi : i<131120 ∨ (131121 < i ∧ i<131144) ∨ 131147 < i) : f.registers i=s.registers i:=by
    simp [f,relocateState,weightReady,NLARootDirectPenaltyCoefficient.snapshot,NLARootDirectPenaltyCoefficient.updates,
      b,re,show i≠131120 by omega,show i≠131121 by omega,show i≠131144 by omega,show i≠131145 by omega,
      show i≠131146 by omega,show i≠131147 by omega]
  refine ⟨f,all,endH,mem,(ie _).trans dn,?_,?_,?_,?_,?_,?_,?_,?_,fun i hi=>(ie i).trans (ni i hi),sz⟩
  · simp [ie,b,m,historyArgs,run,applyAssignment,destination,value,Function.update]
  · simp [ie,b,m,historyArgs,run,applyAssignment,destination,value,Function.update]
  · simp [ie,b,m,historyArgs,run,applyAssignment,destination,value,Function.update]
  · simp [ie,b,m,historyArgs,run,applyAssignment,destination,value,Function.update]
  · simp [ie,b,m,historyArgs,run,applyAssignment,destination,value,Function.update]
  · simp [ie,b,m,historyArgs,run,applyAssignment,destination,value,Function.update]
  · rfl
  · simp only [f,relocateState,weightReady,NLARootDirectPenaltyCoefficient.snapshot,NLARootDirectPenaltyCoefficient.updates,
      List.foldl_cons,List.foldl_nil,Function.update_self,dn,ni 91010 (by decide),level,
      show b.registers=s.registers from re,delta,radius,nu]
    ring

end NLARootBatch.Proxy
end
