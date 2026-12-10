module

public import SpectralRegularisation.Implementation.RootSeedNormalizedRootProgramWork

@[expose] public section

/-! Concrete saved metadata for the physical root producer. This cache is
created by the charged save code; later transfers consume actual register
frames. No mathematical polynomial or future machine execution is cached. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedNormalizedRootCache
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootSeedNormalizedRootProgram

structure Cache (n bits : ℕ) (initial s : MachineState) : Prop where
  dimension : s.indices 93000=n
  metadata : ∀ i,15 ≤ i → i ≤ 30 → s.indices (93000+i)=initial.indices i
  old_frontier : s.indices 93031=initial.indices 31
  precision : s.indices 93045=bits
  zero : s.indices 93090=0

theorem Cache.transfer {n bits : ℕ} {initial s t : MachineState} (h : Cache n bits initial s)
    (hi : ∀ i,93000 ≤ i → i < 93100 → i ≠ 93040 → i ≠ 93041 → t.indices i=s.indices i) :
    Cache n bits initial t := by
  refine ⟨(hi 93000 (by decide) (by decide) (by decide) (by decide)).trans h.dimension,?_,
    (hi 93031 (by decide) (by decide) (by decide) (by decide)).trans h.old_frontier,
    (hi 93045 (by decide) (by decide) (by decide) (by decide)).trans h.precision,
    (hi 93090 (by decide) (by decide) (by decide) (by decide)).trans h.zero⟩
  intro i hi15 hi30
  exact (hi (93000+i) (by omega) (by omega) (by omega) (by omega)).trans (h.metadata i hi15 hi30)

theorem Cache.pc_transfer {n bits : ℕ} {initial s : MachineState} (h : Cache n bits initial s)
    (inputPC outputPC : ℕ) : Cache n bits {initial with pc:=inputPC} {s with pc:=outputPC} := by
  exact ⟨h.dimension,h.metadata,h.old_frontier,h.precision,h.zero⟩

theorem save_cache (n bits : ℕ) (initial : MachineState)
    (hn : initial.indices 0=n) (hb : initial.indices 4500=bits) :
    Cache n bits initial (run saveAssignments initial) := by
  obtain ⟨h0,h15,h17,hN,hFront,hBits,hZero⟩ := save_values initial
  exact ⟨hN.trans hn,save_metadata initial,hFront,hBits.trans hb,hZero⟩

theorem scaleReady_cache {n bits : ℕ} {initial s : MachineState} (h : Cache n bits initial s) :
    Cache n bits initial (scaleReady s) := by
  apply h.transfer
  intro i hi lo h40 h41
  exact (scaleReady_frames s).2.1 i (by omega) (by omega) h40 h41

theorem restored_metadata {n bits : ℕ} {initial s : MachineState} (h : Cache n bits initial s) :
    (run restoreAssignments s).indices 0=n ∧
      (run restoreAssignments s).indices 4500=bits ∧
      (∀ i,15 ≤ i → i ≤ 30 → (run restoreAssignments s).indices i=initial.indices i) := by
  obtain ⟨h0,hFront,hOut,hBits⟩ := restore_values s h.zero
  refine ⟨h0.trans h.dimension,hBits.trans h.precision,?_⟩
  intro i hi hj
  exact (restore_metadata s h.zero i hi hj).trans (h.metadata i hi hj)

theorem scaleReady_pointers {n bits : ℕ} {initial s : MachineState} (h : Cache n bits initial s) :
    (scaleReady s).indices 0=n ∧
      (scaleReady s).indices 15=s.indices 19 ∧
      (scaleReady s).indices 93040=s.indices 19 ∧
      (scaleReady s).indices 93041=s.indices 20 := by
  obtain ⟨h0,h15,h40,h41,h8,h9⟩ := scaleReady_values s h.zero
  exact ⟨h0.trans h.dimension,h15,h40,h41⟩

end NLARootSeedNormalizedRootCache
end
