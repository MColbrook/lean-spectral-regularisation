module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionCacheWork

@[expose] public section

/-! Actual flag read and actual copied-flag/count publication. The real
flag is read from the current source; publishing stores REAL64 and executes
q:=q+1 using the preserved outer one word. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCompactionSetup
open DeterministicSpectralRegularisation
open NLALocalIterationLowNumeratorCompactionProgram NLALocalIterationLowNumeratorCompactionData
open NLALocalIterationLowNumeratorCompactionCache NLALocalIterationLowNumeratorCore
open NLALocalIterationLowNumeratorInitializationData

def setupReady (original : MachineState) (j : ℕ) (s : MachineState) : MachineState :=
  {s with
    pc:=3
    indices:=Function.update s.indices 119147
      (NLALocalIterationLowNumeratorLayout.norms (original.indices 0) (original.indices 1) (original.indices 31)+j)
    registers:=Function.update (Function.update s.registers 64
      (s.memory (NLALocalIterationLowNumeratorLayout.norms (original.indices 0) (original.indices 1) (original.indices 31)+j))) 82 0}

theorem setup_correct {original s : MachineState} {j q : ℕ} (hp : s.pc=0) (h : Cache original j q s) :
    execute setupProgram 3 s=some (setupReady original j s) ∧ Halted setupProgram (setupReady original j s) := by
  constructor
  · simp [execute,step,setupProgram,setupReady,hp,h.norms,h.scan]
  · simp [Halted,setupProgram,setupReady]

theorem protected_ne_setup (i : ℕ) (h : NLALocalIterationLowNumeratorCompactionCache.Protected i) : i≠119147 := by
  unfold NLALocalIterationLowNumeratorCompactionCache.Protected NLALocalIterationLowNumeratorCore.Protected SavedIndex LayoutIndex at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  omega

theorem setup_cache {original s : MachineState} {j q : ℕ} (h : Cache original j q s) :
    Cache original j q (setupReady original j s) := by
  apply NLALocalIterationLowNumeratorCompactionCache.Cache.transfer h
  intro i hi
  simp [setupReady,protected_ne_setup i hi]

theorem setup_values (original : MachineState) (j : ℕ) (s : MachineState) :
    (setupReady original j s).registers 64=s.memory
      (NLALocalIterationLowNumeratorLayout.norms (original.indices 0) (original.indices 1) (original.indices 31)+j) ∧
    (setupReady original j s).registers 82=0 := by simp [setupReady]

def published (original : MachineState) (q : ℕ) (s : MachineState) : MachineState :=
  {s with
    pc:=3
    indices:=Function.update (Function.update s.indices 119148
      (NLALocalIterationLowNumeratorLayout.compactNorms (original.indices 0) (original.indices 1) (original.indices 31)+q)) 119018 (q+1)
    memory:=Function.update s.memory
      (NLALocalIterationLowNumeratorLayout.compactNorms (original.indices 0) (original.indices 1) (original.indices 31)+q) (s.registers 64)}

theorem publish_correct {original s : MachineState} {j q : ℕ} (hp : s.pc=0) (h : Cache original j q s) :
    execute publishProgram 3 s=some (published original q s) ∧ Halted publishProgram (published original q s) := by
  constructor
  · simp [execute,step,publishProgram,published,hp,h.compact_norms,h.active,h.one]
  · simp [Halted,publishProgram,published]

theorem published_index (original : MachineState) (q : ℕ) (s : MachineState) (i : ℕ)
    (h0 : i≠119148) (h1 : i≠119018) : (published original q s).indices i=s.indices i := by
  simp [published,h0,h1]

theorem published_cache {original s : MachineState} {j q : ℕ} (h : Cache original j q s) :
    Cache original j (q+1) (published original q s) := by
  have hs (i : ℕ) (hi : SavedIndex i) : i≠119148 ∧ i≠119018 := by
    unfold SavedIndex at hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  have hl (i : ℕ) (hi : LayoutIndex i) : i≠119148 ∧ i≠119018 := by unfold LayoutIndex at hi;omega
  have hCore : Core original (original.indices 1) (q+1) (published original q s) :=
    ⟨NLALocalIterationLowNumeratorSave.Saved.transfer h.toSaved (fun i hi=>published_index original q s i (hs i hi).1 (hs i hi).2),
      NLALocalIterationLowNumeratorLayoutMetadata.Layout.transfer h.toLayout (fun i hi=>published_index original q s i (hl i hi).1 (hl i hi).2),
      ⟨(published_index original q s _ (by decide) (by decide)).trans h.column,by simp [published]⟩⟩
  exact ⟨hCore,(published_index original q s _ (by decide) (by decide)).trans h.scan⟩

theorem published_flag (original : MachineState) (q : ℕ) (s : MachineState) :
    (published original q s).memory
      (NLALocalIterationLowNumeratorLayout.compactNorms (original.indices 0) (original.indices 1) (original.indices 31)+q)=s.registers 64 := by simp [published]

theorem published_memory (original : MachineState) (q : ℕ) (s : MachineState) (a : ℕ)
    (ha : a≠NLALocalIterationLowNumeratorLayout.compactNorms (original.indices 0) (original.indices 1) (original.indices 31)+q) :
    (published original q s).memory a=s.memory a := by simp [published,ha]

end NLALocalIterationLowNumeratorCompactionSetup
end
