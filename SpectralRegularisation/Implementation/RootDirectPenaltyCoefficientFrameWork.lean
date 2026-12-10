module

public import SpectralRegularisation.Implementation.RootDirectPenaltyCoefficientStateWork

@[expose] public section

/-! Exact readonly and caller-register frames for each pure snapshot. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDirectPenaltyCoefficient
open DeterministicSpectralRegularisation

theorem nat_prepared_frame (s : MachineState) : Frame s (natPrepared s) := by
  unfold natPrepared
  apply snapshot_frame <;> simp
theorem nu_prepared_frame (s : MachineState) : Frame s (nuPrepared s) := by
  unfold nuPrepared
  apply snapshot_frame <;> simp
theorem sum_prepared_frame (s : MachineState) : Frame s (sumPrepared s) := by
  unfold sumPrepared
  apply snapshot_frame <;> simp
theorem prepared_frame (s : MachineState) : Frame s (prepared s) :=
  ((nat_prepared_frame s).trans (nu_prepared_frame (natPrepared s))).trans
    (sum_prepared_frame (nuPrepared (natPrepared s)))
theorem row_started_frame (s : MachineState) : Frame s (rowStarted s) := by
  unfold rowStarted
  apply snapshot_frame <;> simp
theorem inner_read_frame (s : MachineState) : Frame s (innerRead s) := by
  unfold innerRead
  apply snapshot_frame <;> simp
theorem inner_arithmetic_frame (s : MachineState) : Frame s (innerArithmetic s) := by
  unfold innerArithmetic
  apply snapshot_frame <;> simp
theorem inner_next_frame (s : MachineState) : Frame s (innerNext s) := by
  apply ((inner_read_frame s).trans (inner_arithmetic_frame (innerRead s))).trans
  unfold innerNext
  apply snapshot_frame <;> simp
theorem row_next_frame (s : MachineState) : Frame s (rowNext s) := by
  unfold rowNext
  apply snapshot_frame <;> simp
theorem finished_frame (s : MachineState) : Frame s (finished s) := by
  unfold finished
  apply snapshot_frame <;> simp

theorem Frame.pc_transfer {initial s : MachineState} (h : Frame initial s) (pc : ℕ) :
    Frame initial {s with pc:=pc} := ⟨h.memory,h.indices,h.registers⟩

structure Stable (initial s : MachineState) : Prop extends Frame initial s where
  zero : s.indices 118010=0
  one : s.indices 118011=1
  nu_value : s.registers 118005=nu initial
  scale_value : s.registers 118006=2*nu initial*radius initial

theorem Stable.pc_transfer {initial s : MachineState} (h : Stable initial s) (pc : ℕ) :
    Stable initial {s with pc:=pc} :=
  ⟨h.toFrame.pc_transfer pc,h.zero,h.one,h.nu_value,h.scale_value⟩

theorem prepared_stable (s : MachineState) : Stable s (prepared s) := by
  refine ⟨prepared_frame s,?_,?_,?_,?_⟩
  · simp [prepared,sumPrepared,nuPrepared,natPrepared,snapshot,updates]
  · simp [prepared,sumPrepared,nuPrepared,natPrepared,snapshot,updates]
  · norm_num [prepared,sumPrepared,nuPrepared,natPrepared,snapshot,updates,
      nu,order,level,delta,pow_two]
  · norm_num [prepared,sumPrepared,nuPrepared,natPrepared,snapshot,updates,
      nu,order,level,delta,radius,pow_two]
    simp_all [mul_assoc,mul_comm,mul_left_comm]

theorem Stable.row_started {initial s : MachineState} (h : Stable initial s) :
    Stable initial (rowStarted s) := by
  refine ⟨h.toFrame.trans (row_started_frame s),?_,?_,?_,?_⟩
  · simpa [rowStarted,snapshot,updates] using h.zero
  · simpa [rowStarted,snapshot,updates] using h.one
  · simpa [rowStarted,snapshot,updates] using h.nu_value
  · simpa [rowStarted,snapshot,updates] using h.scale_value

theorem Stable.inner_next {initial s : MachineState} (h : Stable initial s) :
    Stable initial (innerNext s) := by
  refine ⟨h.toFrame.trans (inner_next_frame s),?_,?_,?_,?_⟩
  · simpa [innerNext,innerRead,innerArithmetic,snapshot,updates] using h.zero
  · simpa [innerNext,innerRead,innerArithmetic,snapshot,updates] using h.one
  · simpa [innerNext,innerRead,innerArithmetic,snapshot,updates] using h.nu_value
  · simpa [innerNext,innerRead,innerArithmetic,snapshot,updates] using h.scale_value

theorem Stable.row_next {initial s : MachineState} (h : Stable initial s) :
    Stable initial (rowNext s) := by
  refine ⟨h.toFrame.trans (row_next_frame s),?_,?_,?_,?_⟩
  · simpa [rowNext,snapshot,updates] using h.zero
  · simpa [rowNext,snapshot,updates] using h.one
  · simpa [rowNext,snapshot,updates] using h.nu_value
  · simpa [rowNext,snapshot,updates] using h.scale_value

end NLARootDirectPenaltyCoefficient
end
