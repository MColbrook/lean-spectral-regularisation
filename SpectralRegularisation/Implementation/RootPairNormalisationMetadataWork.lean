module

public import SpectralRegularisation.Implementation.RootPairNormalisationProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootPairNormalisation
open DeterministicSpectralRegularisation

theorem Frame.trans {s t f : MachineState} (h : Frame s t) (g : Frame t f) : Frame s f := by
  exact ⟨g.memory.trans h.memory,fun i hi => (g.indices i hi).trans (h.indices i hi),
    fun i hi => (g.reals i hi).trans (h.reals i hi)⟩

theorem Frame.pc_transfer {s f : MachineState} (h : Frame s f) (pc : ℕ) : Frame s {f with pc:=pc} := by
  exact ⟨h.memory,h.indices,h.reals⟩

theorem Frame.relocate {s f : MachineState} (h : Frame s f) (offset : ℕ) : Frame s (relocateState offset f) := by
  exact ⟨h.memory,h.indices,h.reals⟩

theorem Frame.of_scaling {s f : MachineState} (h : NLARootPairScaling.Output s f) : Frame s f := by
  exact ⟨h.memory,fun i hi => congrFun h.indices i,fun i hi => h.high i (by omega)⟩

theorem Frame.of_bisection {s f : MachineState}
    (h : NLARootPositiveSquareBisectionProgram.Output (s.registers 0) (s.indices 0) s f) : Frame s f := by
  refine ⟨h.memory,?_,fun i hi => h.reals i (by omega)⟩
  intro i hi
  rcases hi with hi|hi
  · subst i; exact h.bitsArg
  · exact h.indices i hi

theorem CacheWords.transfer {initial s f : MachineState} (h : CacheWords initial s)
    (hr : ∀ i,20 ≤ i → i ≠ 27 → f.registers i=s.registers i) : CacheWords initial f := by
  refine ⟨(hr 20 (by decide) (by decide)).trans h.scale,
    (hr 21 (by decide) (by decide)).trans h.component0,
    (hr 22 (by decide) (by decide)).trans h.component1,
    (hr 23 (by decide) (by decide)).trans h.component2,
    (hr 24 (by decide) (by decide)).trans h.component3,
    (hr 25 (by decide) (by decide)).trans h.squareSum,?_,
    (hr 30 (by decide) (by decide)).trans h.original0,
    (hr 31 (by decide) (by decide)).trans h.original1,
    (hr 32 (by decide) (by decide)).trans h.original2,
    (hr 33 (by decide) (by decide)).trans h.original3⟩
  rw [hr 26 (by decide) (by decide),hr 20 (by decide) (by decide)]
  exact h.flag

theorem CacheWords.pc_transfer {initial s : MachineState} (h : CacheWords initial s) (pc : ℕ) :
    CacheWords initial {s with pc:=pc} := by
  exact ⟨h.scale,h.component0,h.component1,h.component2,h.component3,h.squareSum,h.flag,
    h.original0,h.original1,h.original2,h.original3⟩

theorem CacheWords.selected {initial s : MachineState} (h : CacheWords initial s) : CacheWords initial (selectedState s) := by
  apply h.transfer
  intro i hi hne
  simp [selectedState,hne]

theorem CacheWords.feed {initial s : MachineState} (h : CacheWords initial s) : CacheWords initial (feedState s) := by
  apply h.transfer
  intro i hi hne
  simp [feedState,show i ≠ 0 by omega]

theorem CacheWords.bisection {initial s f : MachineState} (h : CacheWords initial s)
    (g : NLARootPositiveSquareBisectionProgram.Output (s.registers 0) (s.indices 0) s f) : CacheWords initial f := by
  exact h.transfer (fun i hi hne => g.reals i (by omega))

theorem frame_save (s : MachineState) : Frame s (saveState s) := by
  classical
  refine ⟨rfl,?_,?_⟩
  · intro i hi; rfl
  · intro i hi
    have h30 : i ≠ 30 := by omega
    have h31 : i ≠ 31 := by omega
    have h32 : i ≠ 32 := by omega
    have h33 : i ≠ 33 := by omega
    simp [saveState,h30,h31,h32,h33]

theorem frame_cache (s : MachineState) : Frame s (cacheState s) := by
  classical
  refine ⟨rfl,?_,?_⟩
  · intro i hi; rfl
  · intro i hi
    have h20 : i ≠ 20 := by omega
    have h21 : i ≠ 21 := by omega
    have h22 : i ≠ 22 := by omega
    have h23 : i ≠ 23 := by omega
    have h24 : i ≠ 24 := by omega
    have h25 : i ≠ 25 := by omega
    have h26 : i ≠ 26 := by omega
    simp [cacheState,h20,h21,h22,h23,h24,h25,h26]

theorem frame_feed (s : MachineState) : Frame s (feedState s) := by
  classical
  refine ⟨rfl,?_,?_⟩
  · intro i hi; rfl
  · intro i hi
    have h0 : i ≠ 0 := by omega
    simp [feedState,h0]

theorem frame_zeroFinish (s : MachineState) : Frame s (zeroFinishState s) := by
  classical
  refine ⟨rfl,?_,?_⟩
  · intro i hi; rfl
  · intro i hi
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    have h2 : i ≠ 2 := by omega
    have h3 : i ≠ 3 := by omega
    have h10 : i ≠ 10 := by omega
    have h11 : i ≠ 11 := by omega
    have h12 : i ≠ 12 := by omega
    have h13 : i ≠ 13 := by omega
    have h14 : i ≠ 14 := by omega
    have h15 : i ≠ 15 := by omega
    have h17 : i ≠ 17 := by omega
    simp [zeroFinishState,h0,h1,h2,h3,h10,h11,h12,h13,h14,h15,h17]

theorem frame_positiveA (s : MachineState) : Frame s (positiveAState s) := by
  classical
  refine ⟨rfl,?_,?_⟩
  · intro i hi; rfl
  · intro i hi
    have h14 : i ≠ 14 := by omega
    have h15 : i ≠ 15 := by omega
    have h4 : i ≠ 4 := by omega
    have h5 : i ≠ 5 := by omega
    have h6 : i ≠ 6 := by omega
    have h7 : i ≠ 7 := by omega
    simp [positiveAState,h14,h15,h4,h5,h6,h7]

theorem frame_positiveB (s : MachineState) : Frame s (positiveBState s) := by
  classical
  refine ⟨rfl,?_,?_⟩
  · intro i hi; rfl
  · intro i hi
    have h8 : i ≠ 8 := by omega
    have h9 : i ≠ 9 := by omega
    have h16 : i ≠ 16 := by omega
    have h17 : i ≠ 17 := by omega
    simp [positiveBState,h8,h9,h16,h17]

theorem frame_positiveC (s : MachineState) : Frame s (positiveCState s) := by
  classical
  refine ⟨rfl,?_,?_⟩
  · intro i hi; rfl
  · intro i hi
    have h10 : i ≠ 10 := by omega
    have h11 : i ≠ 11 := by omega
    have h12 : i ≠ 12 := by omega
    have h13 : i ≠ 13 := by omega
    simp [positiveCState,h10,h11,h12,h13]

theorem frame_positiveD (s : MachineState) : Frame s (positiveDState s) := by
  classical
  refine ⟨rfl,?_,?_⟩
  · intro i hi; rfl
  · intro i hi
    have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    have h2 : i ≠ 2 := by omega
    have h3 : i ≠ 3 := by omega
    simp [positiveDState,h0,h1,h2,h3]

theorem frame_selected (s : MachineState) : Frame s (selectedState s) := by
  classical
  refine ⟨rfl,?_,?_⟩
  · intro i hi; rfl
  · intro i hi
    have h27 : i ≠ 27 := by omega
    simp [selectedState,h27]

theorem frame_positiveFinish (s : MachineState) : Frame s (positiveFinishState s) := by
  exact (frame_positiveA s).trans ((frame_positiveB (positiveAState s)).trans
    ((frame_positiveC (positiveBState (positiveAState s))).trans
      (frame_positiveD (positiveCState (positiveBState (positiveAState s))))))

theorem cache_words (s f : MachineState)
    (h : NLARootPairScaling.Output {saveState s with pc:=0} f) : CacheWords s (cacheState f) := by
  have hC : f.registers 4=pairScale (s.registers 0) (s.registers 1) (s.registers 2) (s.registers 3) := by
    simpa [saveState,pairScale] using h.scale
  have h5 : f.registers 5=s.registers 0/pairScale (s.registers 0) (s.registers 1) (s.registers 2) (s.registers 3) := by
    simpa [saveState,hC] using h.scaled0
  have h6 : f.registers 6=s.registers 1/pairScale (s.registers 0) (s.registers 1) (s.registers 2) (s.registers 3) := by
    simpa [saveState,hC] using h.scaled1
  have h7 : f.registers 7=s.registers 2/pairScale (s.registers 0) (s.registers 1) (s.registers 2) (s.registers 3) := by
    simpa [saveState,hC] using h.scaled2
  have h8 : f.registers 8=s.registers 3/pairScale (s.registers 0) (s.registers 1) (s.registers 2) (s.registers 3) := by
    simpa [saveState,hC] using h.scaled3
  have hQ : f.registers 9=pairQ (s.registers 0) (s.registers 1) (s.registers 2) (s.registers 3) := by
    simpa only [h5,h6,h7,h8,pairQ] using h.squareSum
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [cacheState] using hC
  · simpa [cacheState] using h5
  · simpa [cacheState] using h6
  · simpa [cacheState] using h7
  · simpa [cacheState] using h8
  · simpa [cacheState] using hQ
  · simpa [cacheState] using h.flag
  · simpa [cacheState,saveState] using h.high 30 (by decide)
  · simpa [cacheState,saveState] using h.high 31 (by decide)
  · simpa [cacheState,saveState] using h.high 32 (by decide)
  · simpa [cacheState,saveState] using h.high 33 (by decide)

theorem cache_ready (s f : MachineState)
    (h : NLARootPairScaling.Output {saveState s with pc:=0} f) : Ready s (cacheState f) := by
  refine ⟨cache_words s f h,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [cacheState]

theorem Ready.pc_transfer {initial s : MachineState} (h : Ready initial s) (pc : ℕ) : Ready initial {s with pc:=pc} := by
  exact ⟨h.toCacheWords.pc_transfer pc,h.scaleArg,h.componentArg0,h.componentArg1,
    h.componentArg2,h.componentArg3,h.squareSumArg,h.flagArg⟩

theorem Ready.selected {initial s : MachineState} (h : Ready initial s) : Ready initial (selectedState s) := by
  refine ⟨h.toCacheWords.selected,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [selectedState] using h.scaleArg
  · simpa [selectedState] using h.componentArg0
  · simpa [selectedState] using h.componentArg1
  · simpa [selectedState] using h.componentArg2
  · simpa [selectedState] using h.componentArg3
  · simpa [selectedState] using h.squareSumArg
  · simpa [selectedState] using h.flagArg

end NLARootPairNormalisation
end
