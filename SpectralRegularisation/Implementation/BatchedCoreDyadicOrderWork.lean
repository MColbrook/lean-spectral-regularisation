module

public import SpectralRegularisation.Implementation.NaturalCeilLogWork

@[expose] public section

/-! Charged dyadic order selection from ordinary n and width. The imported
eight-entry ceil-log kernel is an unchanged zero-credit source replay. -/
noncomputable section
namespace NLABatchedCoreDyadicOrder
open DeterministicSpectralRegularisation

def choosePrefix : Program := [
  .indexLiteral 26400 0 1,.indexBranchLT 4 1 2 3,
  .indexAdd 105 1 26400 4,.indexAdd 105 4 26400 4]

def orderProgram : Program := embedProgram choosePrefix NLANaturalCeilLog.ceilLogProgram [] .halt

def choiceState (n alpha : ℕ) (s : MachineState) : MachineState :=
  {s with pc:=4,indices:=Function.update (Function.update s.indices 26400 0) 105 (max n alpha)}

theorem orderProgram_length : orderProgram.length=12 := by decide

theorem choose_execute (n alpha : ℕ) (s : MachineState) (hp : s.pc=0)
    (hn : s.indices 4=n) (ha : s.indices 1=alpha) :
    execute orderProgram 3 s=some (choiceState n alpha s) := by
  by_cases h : n<alpha
  · simp [orderProgram,choosePrefix,embedProgram,NLANaturalCeilLog.ceilLogProgram,
      execute,step,hp,hn,ha,h,choiceState,Nat.max_eq_right (Nat.le_of_lt h)]
  · simp [orderProgram,choosePrefix,embedProgram,NLANaturalCeilLog.ceilLogProgram,
      execute,step,hp,hn,ha,h,choiceState,Nat.max_eq_left (Nat.le_of_not_gt h)]

theorem orderProgram_correct (n alpha : ℕ) (s : MachineState) (hp : s.pc=0)
    (hn : s.indices 4=n) (ha : s.indices 1=alpha) :
    ∃ t,execute orderProgram (3*Nat.clog 2 (max n alpha)+8) s=some t ∧ Halted orderProgram t ∧
      t.pc=11 ∧ t.indices 100=Nat.clog 2 (max n alpha) ∧ t.indices 103=2^(t.indices 100) ∧
      n ≤ t.indices 103 ∧ alpha ≤ t.indices 103 ∧ 0<t.indices 103 ∧
      t.indices 103<2*max 1 (max n alpha) ∧
      (∀ k,max n alpha ≤ 2^k → t.indices 100 ≤ k ∧ t.indices 103 ≤ 2^k) ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i,27000 ≤ i → t.indices i=s.indices i) := by
  let a:=choiceState n alpha s
  obtain ⟨t,et,ht,pt,dt,nt,hBound,hPos,hUpper,hLeast,hTarget,mt,rt,it⟩:=
    NLANaturalCeilLog.ceilLogProgram_in_caller choosePrefix [] .halt (max n alpha) a rfl
      (by simp [a,choiceState])
  have eAll : execute orderProgram (3+(3*Nat.clog 2 (max n alpha)+5)) s=some t := by
    rw [execute_add,choose_execute n alpha s hp hn ha,Option.bind_some]
    exact et
  refine ⟨t,?_,ht,?_,dt,nt,(Nat.le_max_left n alpha).trans hBound,
    (Nat.le_max_right n alpha).trans hBound,hPos,hUpper,hLeast,mt,rt,?_⟩
  · rw [show 3*Nat.clog 2 (max n alpha)+8=3+(3*Nat.clog 2 (max n alpha)+5) by omega]
    exact eAll
  · simpa only [choosePrefix,List.length_cons,List.length_nil] using pt
  · intro i his
    have hi : a.indices i=s.indices i := by simp [a,choiceState,show i≠105 by omega,show i≠26400 by omega]
    exact (it i (by omega) (by omega) (by omega) (by omega)).trans hi

theorem computed_order_linear (n alpha N : ℕ) (hn : 0<n) (ha : alpha ≤ 16*n)
    (hN : N<2*max 1 (max n alpha)) : N<32*n := by
  have hn16 : n ≤ 16*n := by omega
  have hb : max 1 (max n alpha) ≤ 16*n := max_le (by omega) (max_le hn16 ha)
  omega

end NLABatchedCoreDyadicOrder
