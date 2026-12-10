module

public import SpectralRegularisation.Implementation.RootInitialCandidateMarshalProgramWork

@[expose] public section

/-! Actual charged metadata conversion, with every source pointer cached
before its low-field overwrite. The two transfers are included in24 ticks.
This module computes no candidate and asserts no eigensystem adoption. -/
noncomputable section
set_option autoImplicit false
namespace NLARootInitialCandidateMarshal
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANaturalIndexSSA
  NLAUniformMatrixScheduler
attribute [local irreducible] NLANaturalIndexCode.run

theorem publish_equations (s : MachineState) :
    ∀ a ∈ publishAssignments,(published s).indices (destination a)=value a (published s).indices := by
  simpa only [published] using run_equations publishAssignments publish_safe {saved s with pc:=0}

theorem cache_values (s : MachineState) :
    (published s).indices 115000=0 ∧
      ∀ d i,(d,i) ∈ cacheMap → (published s).indices d=s.indices i := by
  have hHigh (i : ℕ) (hi : 115000 ≤ i) : (published s).indices i=(saved s).indices i := by
    apply publish_frame
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  refine ⟨(hHigh 115000 (by omega)).trans (save_values s).1,?_⟩
  intro d i hi
  have hd : 115000 ≤ d := by
    simp only [cacheMap,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hi
    omega
  exact (hHigh d hd).trans ((save_values s).2 d i hi)

theorem published_copies (s : MachineState) :
    (published s).indices 16=s.indices 17 ∧ (published s).indices 17=s.indices 16 ∧
    (published s).indices 18=s.indices 17 ∧ (published s).indices 19=s.indices 96081 ∧
    (published s).indices 20=s.indices 19 ∧ (published s).indices 21=s.indices 20 ∧
    (published s).indices 1=1 ∧ (published s).indices 2=1 := by
  have eqs:=publish_equations s
  have hz:=(cache_values s).1
  have hc:=(cache_values s).2
  have h16:=eqs (.add 16 115017 115000) (by simp [publishAssignments])
  have h17:=eqs (.add 17 115016 115000) (by simp [publishAssignments])
  have h18:=eqs (.add 18 115017 115000) (by simp [publishAssignments])
  have h19:=eqs (.add 19 115022 115000) (by simp [publishAssignments])
  have h20:=eqs (.add 20 115019 115000) (by simp [publishAssignments])
  have h21:=eqs (.add 21 115020 115000) (by simp [publishAssignments])
  have h1:=eqs (.literal 1 1) (by simp [publishAssignments])
  have h2:=eqs (.literal 2 1) (by simp [publishAssignments])
  simp only [destination,value,hz,Nat.add_zero] at h16 h17 h18 h19 h20 h21 h1 h2
  rw [hc 115017 17 (by simp [cacheMap])] at h16 h18
  rw [hc 115016 16 (by simp [cacheMap])] at h17
  rw [hc 115022 96081 (by simp [cacheMap])] at h19
  rw [hc 115019 19 (by simp [cacheMap])] at h20
  rw [hc 115020 20 (by simp [cacheMap])] at h21
  exact ⟨h16,h17,h18,h19,h20,h21,h1,h2⟩

theorem published_index_frame (s : MachineState) (i : ℕ)
    (hLow : i<115000 ∨ 115046 ≤ i) (hi : i ∉ [1,2,16,17,18,19,20,21]) :
    (published s).indices i=s.indices i := by
  exact (publish_frame {saved s with pc:=0} i hi).trans (save_frame s i hLow)

theorem published_memory (s : MachineState) : (published s).memory=s.memory := by
  unfold published
  rw [run_memory]
  exact run_memory saveAssignments {s with pc:=0}

theorem published_reals (s : MachineState) : (published s).registers=s.registers := by
  unfold published
  rw [run_reals]
  exact run_reals saveAssignments {s with pc:=0}

theorem marshal_executes (s : MachineState) (hp : s.pc=0) :
    execute marshalProgram 24 s=some {published s with pc:=size} ∧
      Halted marshalProgram {published s with pc:=size} := by
  have hs:=program_correct saveAssignments {s with pc:=0} rfl
  have hp':=program_correct publishAssignments {saved s with pc:=0} rfl
  have hTrace : ChainExecution sources s 24 (published s) := by
    apply ChainExecution.cons (program saveAssignments) [program publishAssignments]
      s (saved s) (published s) 14 (8+1+0)
    · simpa only [saved,lengths.1] using hs.1
    · simpa only [saved] using hs.2.1
    · apply ChainExecution.cons (program publishAssignments) [] (saved s) (published s) (published s) 8 0
      · simpa only [published,lengths.2] using hp'.1
      · simpa only [published] using hp'.2.1
      · exact .nil (published s)
  have he:=NLARootChargedChainEndpoint.chain_executes sources size (by simp [sources])
    s (published s) 24 hp hTrace
  exact ⟨he,program_halted _ rfl⟩

end NLARootInitialCandidateMarshal
end
