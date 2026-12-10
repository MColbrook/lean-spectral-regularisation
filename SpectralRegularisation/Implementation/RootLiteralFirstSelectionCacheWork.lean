module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionDataWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Actual source-pointer cache and selector argument setters.
The SSA/frame argument follows the independently reviewed Root46 marshaler,
with attribution and zero repeated compiler-proof credit. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralFirstSelection
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANaturalIndexSSA
attribute [local irreducible] NLANaturalIndexCode.run

def cached (s : MachineState) : MachineState := run cacheAssignments {s with pc:=0}

def selectorReady (s : MachineState) : MachineState := run selectorAssignments {s with pc:=0}

theorem setter_lengths : cacheAssignments.length=15 ∧ selectorAssignments.length=7 := by decide

theorem cache_safe : Safe cacheAssignments := by decide

theorem selector_safe : Safe selectorAssignments := by decide

theorem cache_frame (s : MachineState) (i : ℕ) (h15 : i≠15) (h16 : i≠16)
    (hi : i<120000 ∨ 120200 ≤ i) : (cached s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [cacheAssignments,cacheMap,List.map_cons,List.map_nil,List.mem_append,
    List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with ((rfl|rfl|rfl)|(rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl))|(rfl|rfl) <;>
    simp only [destination] <;> omega

theorem cache_literals (s : MachineState) :
    (cached s).indices 120090=0 ∧ (cached s).indices 120091=1 ∧ (cached s).indices 120092=2 := by
  have eqs:=run_equations cacheAssignments cache_safe {s with pc:=0}
  exact ⟨eqs (.literal 120090 0) (by simp [cacheAssignments]),
    eqs (.literal 120091 1) (by simp [cacheAssignments]),
    eqs (.literal 120092 2) (by simp [cacheAssignments])⟩

theorem cache_values (s : MachineState) :
    ∀ d i,(d,i)∈cacheMap → (cached s).indices d=s.indices i := by
  have eqs:=run_equations cacheAssignments cache_safe {s with pc:=0}
  intro d i hi
  have hSource : i<120000 ∧ i≠15 ∧ i≠16 := by
    simp only [cacheMap,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hi
    omega
  have hm : Assignment.add d i 120090∈cacheAssignments := by
    simp only [cacheAssignments,List.mem_append,List.mem_map]
    exact Or.inl (Or.inr ⟨(d,i),hi,rfl⟩)
  have h:=eqs (.add d i 120090) hm
  change (cached s).indices d=(cached s).indices i+(cached s).indices 120090 at h
  rw [cache_frame s i hSource.2.1 hSource.2.2 (Or.inl hSource.1),
    (cache_literals s).1,Nat.add_zero] at h
  exact h

theorem cache_basis_inputs (s : MachineState) :
    (cached s).indices 15=s.indices 91088 ∧ (cached s).indices 16=s.indices 91089 := by
  have eqs:=run_equations cacheAssignments cache_safe {s with pc:=0}
  have h15:=eqs (.add 15 120002 120090) (by simp [cacheAssignments])
  have h16:=eqs (.add 16 120003 120090) (by simp [cacheAssignments])
  change (cached s).indices 15=(cached s).indices 120002+(cached s).indices 120090 at h15
  change (cached s).indices 16=(cached s).indices 120003+(cached s).indices 120090 at h16
  rw [cache_values s 120002 91088 (by simp [cacheMap]),(cache_literals s).1,Nat.add_zero] at h15
  rw [cache_values s 120003 91089 (by simp [cacheMap]),(cache_literals s).1,Nat.add_zero] at h16
  exact ⟨h15,h16⟩

theorem selector_frame (s : MachineState) (i : ℕ)
    (hi : i∉[114001,114002,114003,120010,120011,120012,120013]) :
    (selectorReady s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [selectorAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [destination] <;>
    intro he <;> apply hi <;> simp [he]

theorem selector_values (s : MachineState) (hz : s.indices 120090=0) :
    (selectorReady s).indices 114001=s.indices 120004 ∧
    (selectorReady s).indices 114002=s.indices 15 ∧
    (selectorReady s).indices 114003=s.indices 16 ∧
    (selectorReady s).indices 120010=s.indices 15 ∧
    (selectorReady s).indices 120011=s.indices 16 ∧
    (selectorReady s).indices 120012=s.indices 17 ∧
    (selectorReady s).indices 120013=s.indices 31 := by
  have eqs:=run_equations selectorAssignments selector_safe {s with pc:=0}
  have one (d i : ℕ) (hm : Assignment.add d i 120090∈selectorAssignments)
      (hi : i∉[114001,114002,114003,120010,120011,120012,120013]) :
      (selectorReady s).indices d=s.indices i := by
    have h:=eqs (.add d i 120090) hm
    change (selectorReady s).indices d=(selectorReady s).indices i+(selectorReady s).indices 120090 at h
    rwa [selector_frame s i hi,selector_frame s 120090 (by decide),hz,Nat.add_zero] at h
  exact ⟨one _ _ (by simp [selectorAssignments]) (by decide),
    one _ _ (by simp [selectorAssignments]) (by decide),
    one _ _ (by simp [selectorAssignments]) (by decide),
    one _ _ (by simp [selectorAssignments]) (by decide),
    one _ _ (by simp [selectorAssignments]) (by decide),
    one _ _ (by simp [selectorAssignments]) (by decide),
    one _ _ (by simp [selectorAssignments]) (by decide)⟩

theorem setters_memory_reals (s : MachineState) :
    (cached s).memory=s.memory ∧ (cached s).registers=s.registers ∧
    (selectorReady s).memory=s.memory ∧ (selectorReady s).registers=s.registers :=
  ⟨run_memory _ _,run_reals _ _,run_memory _ _,run_reals _ _⟩

theorem cache_executes (s : MachineState) :
    execute (NLANaturalIndexCode.program cacheAssignments) 15 {s with pc:=0}=some (cached s) ∧
      Halted (NLANaturalIndexCode.program cacheAssignments) (cached s) := by
  have h:=program_correct cacheAssignments {s with pc:=0} rfl
  exact ⟨by simpa only [setter_lengths.1,cached] using h.1,by simpa only [cached] using h.2.1⟩

theorem selector_executes (s : MachineState) :
    execute (NLANaturalIndexCode.program selectorAssignments) 7 {s with pc:=0}=some (selectorReady s) ∧
      Halted (NLANaturalIndexCode.program selectorAssignments) (selectorReady s) := by
  have h:=program_correct selectorAssignments {s with pc:=0} rfl
  exact ⟨by simpa only [setter_lengths.2,selectorReady] using h.1,by simpa only [selectorReady] using h.2.1⟩

end NLARootLiteralFirstSelection
end
