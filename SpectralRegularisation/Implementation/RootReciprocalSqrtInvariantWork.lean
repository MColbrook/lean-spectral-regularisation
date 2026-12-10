module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.RootReciprocalSqrtPhasesWork
public import SpectralRegularisation.Implementation.RootReciprocalSqrtIterationWork

@[expose] public section

/-! Finite register invariant for the actual Newton program.
The endpoint theorem below derives this invariant from raw inputs. -/
noncomputable section
set_option autoImplicit false
namespace NLARootReciprocalSqrt
open DeterministicSpectralRegularisation

structure Valid (k j : ℕ) (initial s : MachineState) : Prop where
  pc_eq : s.pc=4
  count_eq : s.indices 84000=k
  counter_eq : s.indices 84001=j
  one_eq : s.indices 84002=1
  input_eq : s.registers 0=initial.registers 0
  value_eq : s.registers 1=iterate (initial.registers 0) (initial.registers 1) j
  three_eq : s.registers 4=3
  half_eq : s.registers 5=1/2
  memory_eq : s.memory=initial.memory
  index_frame : ∀ i, i≠84001 → i≠84002 → s.indices i=initial.indices i
  real_frame : ∀ i, 6 ≤ i → s.registers i=initial.registers i

theorem newtonReady_valid (k : ℕ) (initial : MachineState)
    (hk : initial.indices 84000=k) : Valid k 0 initial (newtonReady initial) := by
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,rfl,?_,?_⟩
  · simp [newtonReady,hk]
  · simp [newtonReady]
  · simp [newtonReady]
  · simp [newtonReady]
  · simp [newtonReady,iterate]
  · simp [newtonReady]
  · simp [newtonReady]
  · intro i hi1 hi2
    simp [newtonReady,hi1,hi2]
  · intro i hi
    simp [newtonReady,show i≠4 by omega,show i≠5 by omega]

theorem newtonRound_valid (k j : ℕ) (initial s : MachineState)
    (h : Valid k j initial s) : Valid k (j+1) initial (newtonRound s) := by
  have hf := newtonRound_frame s
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,h.memory_eq,?_,?_⟩
  · exact (hf.2.1 84000 (by decide)).trans h.count_eq
  · rw [(newtonRound_values s).2,h.counter_eq]
  · exact (hf.2.1 84002 (by decide)).trans h.one_eq
  · exact hf.2.2.1.trans h.input_eq
  · rw [(newtonRound_values s).1,h.input_eq,h.value_eq]
    rfl
  · exact hf.2.2.2.1.trans h.three_eq
  · exact hf.2.2.2.2.1.trans h.half_eq
  · intro i hi1 hi2
    exact (hf.2.1 i hi1).trans (h.index_frame i hi1 hi2)
  · intro i hi
    exact (hf.2.2.2.2.2 i hi).trans (h.real_frame i hi)

theorem newton_iterations (k j : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (hk : initial.indices 84000=k) (hj : j ≤ k) :
    ∃ s, execute newtonProgram (4+8*j) initial=some s ∧ Valid k j initial s := by
  induction j with
  | zero =>
    refine ⟨newtonReady initial,?_,newtonReady_valid k initial hk⟩
    simpa using newton_setup initial hp
  | succ j ih =>
    obtain ⟨s,he,hv⟩ := ih (by omega)
    have hguard : s.indices 84001 < s.indices 84000 := by
      rw [hv.counter_eq,hv.count_eq]
      omega
    have hbody := newton_body s hv.pc_eq hguard hv.one_eq hv.three_eq hv.half_eq
    refine ⟨newtonRound s,?_,newtonRound_valid k j initial s hv⟩
    rw [show 4+8*(j+1)=(4+8*j)+8 by omega,execute_add,he]
    exact hbody

end NLARootReciprocalSqrt
end
