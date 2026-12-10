module

/- Attributed source port of BatchedCoreStoppedArgumentsWork; original pinned source SHA256 f2fd3b88b1440e3a52dc8f635ee09053fcde0dd21beb1d87b1612189f0837d29. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedCacheWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreStoppedArguments
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreTwoProductData NLAFFTClientBatchedCoreStoppedProgram
open NLAFFTClientBatchedCoreStoppedData NLAFFTClientBatchedCoreStoppedCache

def rootAddresses : List ℕ := [26000,26001,26002,26003,26004,26005,26006,26007,
  26008,26009,26010,26011,26012,26013,26014,26030,26031,26032,26042,26045,26050]

theorem root_transfer (L : Layout) (s t : MachineState) (h : RootCached L s)
    (hi : ∀ i∈rootAddresses,t.indices i=s.indices i) : RootCached L t := by
  constructor
  · exact (hi 26000 (by decide)).trans h.order_eq
  · exact (hi 26001 (by decide)).trans h.alpha_eq
  · exact (hi 26002 (by decide)).trans h.beta_eq
  · exact (hi 26003 (by decide)).trans h.channels_eq
  · exact (hi 26004 (by decide)).trans h.precision_eq
  · exact (hi 26005 (by decide)).trans h.weightCount_eq
  · exact (hi 26006 (by decide)).trans h.outputCount_eq
  · exact (hi 26007 (by decide)).trans h.shift_eq
  · exact (hi 26008 (by decide)).trans h.mode_eq
  · exact (hi 26009 (by decide)).trans h.weights_eq
  · exact (hi 26010 (by decide)).trans h.left_eq
  · exact (hi 26011 (by decide)).trans h.right_eq
  · exact (hi 26012 (by decide)).trans h.output_eq
  · exact (hi 26013 (by decide)).trans h.buffer_eq
  · exact (hi 26014 (by decide)).trans h.arena_eq
  · exact (hi 26030 (by decide)).trans h.zero_eq
  · exact (hi 26031 (by decide)).trans h.one_eq
  · exact (hi 26032 (by decide)).trans h.two_eq
  · exact (hi 26042 (by decide)).trans h.slotWords_eq
  · exact (hi 26045 (by decide)).trans h.commonBuffer_eq
  · exact (hi 26050 (by decide)).trans h.leftWords_eq

theorem root_run (L : Layout) (args : List Assignment) (s : MachineState) (h : RootCached L s)
    (hw : ∀ a∈args,destination a∉rootAddresses) : RootCached L (run args s) := by
  apply root_transfer L s _ h
  intro i hi
  apply run_index_outside
  intro a ha he
  apply hw a ha
  exact he ▸ hi

theorem lower_values (L : Layout) (level g N shift vs ws h : ℕ) (s : MachineState)
    (hc : Progress L level g N shift vs ws s) (hh : s.indices 1611=h) :
    Inputs (lowerLayout L g h shift vs ws) (run lowerAssignments s) := by
  constructor <;> simp [lowerAssignments,run,applyAssignment,destination,value,
    lowerLayout,currentLayout,hh,hc.channels_eq,hc.left_eq,hc.right_eq,hc.shift_eq,
    hc.root.order_eq,hc.root.alpha_eq,hc.root.beta_eq,hc.root.weightCount_eq,
    hc.root.outputCount_eq,hc.root.weights_eq,hc.root.output_eq,hc.root.arena_eq,
    hc.root.commonBuffer_eq,hc.root.zero_eq]

theorem leaf_values (L : Layout) (level g N shift vs ws : ℕ) (s : MachineState)
    (hc : Progress L level g N shift vs ws s) :
    Inputs {currentLayout L g N shift vs ws with mode:=1} (run leafAssignments s) := by
  constructor <;> simp [leafAssignments,run,applyAssignment,destination,value,
    currentLayout,hc.channels_eq,hc.precision_eq,hc.left_eq,hc.right_eq,hc.shift_eq,
    hc.root.order_eq,hc.root.alpha_eq,hc.root.beta_eq,hc.root.weightCount_eq,
    hc.root.outputCount_eq,hc.root.weights_eq,hc.root.output_eq,hc.root.arena_eq,
    hc.root.commonBuffer_eq,hc.root.zero_eq]

theorem cross_values (L : Layout) (level g N shift vs ws h : ℕ) (s : MachineState)
    (hc : Progress L level g N shift vs ws s) (hh : s.indices 26027=h) :
    let t:=run crossAssignments s
    t.indices 0=L.alpha ∧ t.indices 1=L.beta ∧ t.indices 2=g ∧ t.indices 3=h ∧
      t.indices 15=vs ∧ t.indices 16=ws ∧ t.indices 17=slotLeft L (level+1) ∧
      t.indices 18=slotRight L (level+1) := by
  simp [crossAssignments,run,applyAssignment,destination,value,
    hc.level_eq,hc.channels_eq,hc.left_eq,hc.right_eq,hh,hc.root.zero_eq,hc.root.one_eq,
    hc.root.alpha_eq,hc.root.beta_eq,hc.root.buffer_eq,hc.root.slotWords_eq,
    hc.root.leftWords_eq,slotLeft,slotRight]

theorem arguments_keep_root (L : Layout) (args : List Assignment) (s : MachineState)
    (hc : RootCached L s)
    (ha : args=halfAssignments ∨ args=lowerAssignments ∨ args=crossAssignments ∨
      args=advanceAssignments ∨ args=leafAssignments) : RootCached L (run args s) := by
  apply root_run L args s hc
  rcases ha with ha|ha|ha|ha|ha <;> subst args <;>
    simp [halfAssignments,lowerAssignments,crossAssignments,advanceAssignments,leafAssignments,
      destination,rootAddresses]

theorem progress_run (L : Layout) (args : List Assignment)
    (level g N shift vs ws : ℕ) (s : MachineState) (hc : Progress L level g N shift vs ws s)
    (hw : ∀ a∈args,destination a∉cacheAddresses) :
    Progress L level g N shift vs ws (run args s) := by
  apply progress_transfer L level g N shift vs ws s _ hc
  intro i hi
  apply run_index_outside
  intro a ha he
  apply hw a ha
  exact he ▸ hi

theorem arguments_keep_progress (L : Layout) (args : List Assignment)
    (level g N shift vs ws : ℕ) (s : MachineState) (hc : Progress L level g N shift vs ws s)
    (ha : args=halfAssignments ∨ args=lowerAssignments ∨ args=crossAssignments ∨ args=leafAssignments) :
    Progress L level g N shift vs ws (run args s) := by
  apply progress_run L args level g N shift vs ws s hc
  rcases ha with ha|ha|ha|ha <;> subst args <;>
    simp [halfAssignments,lowerAssignments,crossAssignments,leafAssignments,destination,cacheAddresses]

theorem advance_values (L : Layout) (level g N shift vs ws h : ℕ) (s : MachineState)
    (hc : Progress L level g N shift vs ws s) (hh : s.indices 26027=h)
    (hg : s.indices 2=2*g) (hN : s.indices 3=h)
    (hv : s.indices 15=slotLeft L (level+1)) (hw : s.indices 16=slotRight L (level+1)) :
    Progress L (level+1) (2*g) h (shift+h) (slotLeft L (level+1))
      (slotRight L (level+1)) (run advanceAssignments s) := by
  refine ⟨arguments_keep_root L advanceAssignments s hc.root (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
    ?_,?_,?_,?_,?_,?_⟩ <;>
    simp [advanceAssignments,run,applyAssignment,destination,value,
      hc.level_eq,hc.shift_eq,hc.root.zero_eq,hc.root.one_eq,hh,hg,hN,hv,hw]

end NLAFFTClientBatchedCoreStoppedArguments
