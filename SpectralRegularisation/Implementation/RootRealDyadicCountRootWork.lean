module

public import SpectralRegularisation.Implementation.RootRealDyadicCountMathWork
public import SpectralRegularisation.Implementation.RootRealDyadicCountPhasesWork

@[expose] public section

/-! Complete raw and embedded execution of the actual real-input count loop.
The returned natural count is computed by the program. The specification's
noncomputable minimum and logarithm are not machine instructions or inputs. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRealDyadicCount
open DeterministicSpectralRegularisation

structure Result (initial final : MachineState) : Prop where
  count_eq : final.indices 0=ceiling (initial.registers 0)
  power : final.registers 1=(2:ℝ)^(final.indices 0)
  positive : 0 < final.registers 1
  bound : initial.registers 0 ≤ final.registers 1
  minimal : ∀ j,j < final.indices 0 → (2:ℝ)^j < initial.registers 0
  input_preserved : final.registers 0=initial.registers 0
  memory_preserved : final.memory=initial.memory
  index_frame : ∀ i,2 ≤ i → final.indices i=initial.indices i
  real_frame : ∀ i,3 ≤ i → final.registers i=initial.registers i

theorem count_loop (remaining k : ℕ) (initial : MachineState)
    (hsum : k+remaining=ceiling (initial.registers 0)) :
    execute countProgram (3*remaining+1) (atCount initial 4 k)=
      some (atCount initial 7 (ceiling (initial.registers 0))) := by
  induction remaining generalizing k with
  | zero =>
    have hk : k=ceiling (initial.registers 0) := by omega
    subst k
    simpa using (count_finish initial _ (ceiling_spec _)).1
  | succ remaining ih =>
    have hlt : k < ceiling (initial.registers 0) := by omega
    have hg := ceiling_min (initial.registers 0) k hlt
    have hn := ih (k+1) (by omega)
    rw [show 3*(remaining+1)+1=3+(3*remaining+1) by omega,
      execute_add,count_grow initial k hg]
    exact hn

theorem countProgram_correct (initial : MachineState) (hp : initial.pc=0) :
    ∃final,execute countProgram (3*ceiling (initial.registers 0)+5) initial=some final ∧
      Halted countProgram final ∧ final.pc=7 ∧ Result initial final := by
  let k := ceiling (initial.registers 0)
  have hf := count_finish initial k (ceiling_spec _)
  refine ⟨atCount initial 7 k,?_,hf.2,rfl,?_⟩
  · rw [show 3*ceiling (initial.registers 0)+5=
        4+(3*ceiling (initial.registers 0)+1) by omega,execute_add,count_setup initial hp]
    exact count_loop k 0 initial (by simp [k])
  · have hframes := atCount_frames initial 7 k
    refine ⟨by simp [atCount,k],by simp [atCount],?_,?_,?_,
      by simp [atCount],hframes.1,hframes.2.1,hframes.2.2⟩
    · simpa [atCount] using (pow_pos (by norm_num : (0:ℝ) < 2) k)
    · simpa [atCount,k] using ceiling_spec (initial.registers 0)
    · intro j hj
      have hj' : j < ceiling (initial.registers 0) := by simpa [atCount,k] using hj
      exact ceiling_min (initial.registers 0) j hj'

theorem countProgram_log_clock (x : ℝ) (hx : 1 ≤ x) :
    ((3*ceiling x+5 : ℕ):ℝ) ≤ (3/Real.log 2)*Real.log x+8 := by
  have h := ceiling_log_bound x hx
  calc
    _=3*(ceiling x:ℝ)+5 := by push_cast; ring
    _ ≤ 3*(Real.log x/Real.log 2+1)+5 := by linarith
    _=(3/Real.log 2)*Real.log x+8 := by ring

theorem countProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hp : s.pc=before.length) :
    ∃final,execute (embedProgram before countProgram after stop)
        (3*ceiling (s.registers 0)+5) s=some final ∧
      (embedProgram before countProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+7 ∧ Result s final := by
  let initial : MachineState := {s with pc:=0}
  obtain ⟨f,he,hh,hpc,hr⟩ := countProgram_correct initial rfl
  have hs : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hp]
  have hec := embedProgram_execute before countProgram after stop _ initial f he
  rw [hs] at hec
  refine ⟨relocateState before.length f,hec,
    embedProgram_halt_target before countProgram after stop f hh,
    congrArg (before.length+·) hpc,?_⟩
  exact ⟨hr.count_eq,hr.power,hr.positive,hr.bound,hr.minimal,
    hr.input_preserved,hr.memory_preserved,hr.index_frame,hr.real_frame⟩

end NLARootRealDyadicCount
end
