module

public import SpectralRegularisation.Implementation.RootDirectPenaltyCoefficientStateWork

@[expose] public section

/-! Exact charged stage equations for the approved code, following the
ordinary execute_add/step method of the checked squared-sum producer.
No interpreter, trace premise, resource override or native reduction. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDirectPenaltyCoefficient
open DeterministicSpectralRegularisation

theorem nat_preparation_execution (s : MachineState) (hp : s.pc=0) :
    execute coefficientProgram 6 s=some (natPrepared s) := by
  simp [execute,step,coefficientProgram,hp,natPrepared,snapshot,updates]

theorem nu_preparation_execution (s : MachineState) (hp : s.pc=6)
    (hd : 0<s.registers 90000) :
    execute coefficientProgram 8 s=some (nuPrepared s) := by
  have hd2 : s.registers 90000*s.registers 90000≠0 := mul_ne_zero (ne_of_gt hd) (ne_of_gt hd)
  simp [execute,step,coefficientProgram,hp,hd2,nuPrepared,snapshot,updates]

theorem sum_preparation_execution (s : MachineState) (hp : s.pc=14) :
    execute coefficientProgram 5 s=some (sumPrepared s) := by
  simp [execute,step,coefficientProgram,hp,sumPrepared,snapshot,updates]

theorem preparation_execution (s : MachineState) (hp : s.pc=0)
    (hd : 0<s.registers 90000) :
    execute coefficientProgram 19 s=some (prepared s) := by
  have hdN : 0<(natPrepared s).registers 90000 := by
    simpa only [natPrepared,snapshot,updates,List.foldl_nil] using hd
  rw [show 19=6+(8+5) by decide,execute_add,nat_preparation_execution s hp,Option.bind_some,
    execute_add,nu_preparation_execution (natPrepared s) rfl hdN,Option.bind_some,
    sum_preparation_execution (nuPrepared (natPrepared s)) rfl]
  rfl

theorem row_start_execution (s : MachineState) (hp : s.pc=19)
    (hg : s.indices 118023<s.indices 0) (hOne : s.indices 118011=1) (hZero : s.indices 118010=0) :
    execute coefficientProgram 9 s=some (rowStarted s) := by
  simp [execute,step,coefficientProgram,hp,hg,hOne,hZero,rowStarted,snapshot,updates,Nat.add_assoc]

theorem inner_read_execution (s : MachineState) (hp : s.pc=29) (hOne : s.indices 118011=1) :
    execute coefficientProgram 8 s=some (innerRead s) := by
  simp [execute,step,coefficientProgram,hp,hOne,innerRead,snapshot,updates,Nat.add_assoc]

theorem inner_arithmetic_execution (s : MachineState) (hp : s.pc=37) :
    execute coefficientProgram 8 s=some (innerArithmetic s) := by
  simp [execute,step,coefficientProgram,hp,innerArithmetic,snapshot,updates]
  funext i
  simp only [Function.update_apply]
  split_ifs <;> simp_all

theorem inner_counter_execution (s : MachineState) (hp : s.pc=45) (hOne : s.indices 118011=1) :
    execute coefficientProgram 1 s=some (snapshot s 28 [(118024,s.indices 118024+1)] []) := by
  simp [execute,step,coefficientProgram,hp,hOne,snapshot,updates]

theorem inner_iteration_execution (s : MachineState) (hp : s.pc=28)
    (hg : s.indices 118024<s.indices 0) (hOne : s.indices 118011=1) :
    execute coefficientProgram 18 s=some (innerNext s) := by
  have hb : execute coefficientProgram 1 s=some {s with pc:=29} := by
    simp [execute,step,coefficientProgram,hp,hg]
  have hr : execute coefficientProgram 8 {s with pc:=29}=some (innerRead s) :=
    inner_read_execution {s with pc:=29} rfl hOne
  have ha : execute coefficientProgram 8 (innerRead s)=some (innerArithmetic (innerRead s)) :=
    inner_arithmetic_execution (innerRead s) rfl
  have ho : (innerArithmetic (innerRead s)).indices 118011=1 := by
    simpa [innerArithmetic,innerRead,snapshot,updates] using hOne
  have hc:=inner_counter_execution (innerArithmetic (innerRead s)) rfl ho
  rw [show 18=1+(8+(8+1)) by decide,execute_add,hb,Option.bind_some,
    execute_add,hr,Option.bind_some,execute_add,ha,Option.bind_some,hc]
  simp [innerNext,innerArithmetic,innerRead,snapshot,updates]

theorem inner_stop_execution (s : MachineState) (hp : s.pc=28)
    (hg : ¬s.indices 118024<s.indices 0) :
    execute coefficientProgram 1 s=some {s with pc:=46} := by
  simp [execute,step,coefficientProgram,hp,hg]

theorem row_finish_execution (s : MachineState) (hp : s.pc=46) (hOne : s.indices 118011=1) :
    execute coefficientProgram 9 s=some (rowNext s) := by
  simp [execute,step,coefficientProgram,hp,hOne,rowNext,snapshot,updates]
  funext i
  simp only [Function.update_apply]
  split_ifs <;> simp_all

theorem ending_execution (s : MachineState) (hp : s.pc=19)
    (hg : ¬s.indices 118023<s.indices 0) :
    execute coefficientProgram 3 s=some (finished s) := by
  simp [execute,step,coefficientProgram,hp,hg,finished,snapshot,updates]

theorem ending_halted (s : MachineState) : Halted coefficientProgram (finished s) := by
  rfl

end NLARootDirectPenaltyCoefficient
end
