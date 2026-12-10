module

public import SpectralRegularisation.Implementation.RootOldPoleInitialRuntimeCacheWork

@[expose] public section

/-! Persistent external frames and the separate private-cache preservation
of each reused physical stage. No runtime state or successful trace is an
input assumption at the final raw endpoint. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleInitialRuntimeState
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootOldPoleInitialRuntimeProgram NLARootOldPoleInitialRuntimeCache

def StableIndex (i : ℕ) : Prop := 90000 ≤ i ∧ (i < 104000 ∨ 105000 ≤ i) ∧
  (i < 106000 ∨ 107000 ≤ i) ∧ (i < 107600 ∨ 107700 ≤ i) ∧ (i < 91092 ∨ 91097 ≤ i)

def ProtectedReal (i : ℕ) : Prop := 79 ≤ i ∧ (i < 106000 ∨ 107000 ≤ i)

structure Frame (lower upper : ℕ) (initial final : MachineState) : Prop where
  memory : ∀ a,a < lower ∨ upper ≤ a → final.memory a=initial.memory a
  indices : ∀ i,StableIndex i → final.indices i=initial.indices i
  reals : ∀ i,ProtectedReal i → final.registers i=initial.registers i

theorem Frame.trans {lower upper : ℕ} {initial middle final : MachineState}
    (h : Frame lower upper initial middle) (k : Frame lower upper middle final) :
    Frame lower upper initial final :=
  ⟨fun a ha=>(k.memory a ha).trans (h.memory a ha),
    fun i hi=>(k.indices i hi).trans (h.indices i hi),
    fun i hi=>(k.reals i hi).trans (h.reals i hi)⟩

theorem Frame.pc_transfer {lower upper : ℕ} {initial final : MachineState}
    (h : Frame lower upper initial final) (first last : ℕ) :
    Frame lower upper {initial with pc:=first} {final with pc:=last} := ⟨h.memory,h.indices,h.reals⟩

theorem Frame.of_reset_initial {lower upper : ℕ} {initial final : MachineState}
    (h : Frame lower upper {initial with pc:=0} final) : Frame lower upper initial final :=
  ⟨h.memory,h.indices,h.reals⟩

theorem Frame.of_kernel {lower upper start finish : ℕ} {initial final : MachineState}
    (hs : lower ≤ start) (he : finish ≤ upper)
    (hm : ∀ a,a < start ∨ finish ≤ a → final.memory a=initial.memory a)
    (hi : ∀ i,StableIndex i → final.indices i=initial.indices i)
    (hr : ∀ i,ProtectedReal i → final.registers i=initial.registers i) : Frame lower upper initial final :=
  ⟨fun a ha=>hm a (by rcases ha with ha|ha;exact Or.inl (lt_of_lt_of_le ha hs);exact Or.inr (he.trans ha)),hi,hr⟩

theorem scalar_frame {lower upper : ℕ} {initial final : MachineState}
    (h : NLARootOldPoleInitialScalar.Result initial final) : Frame lower upper initial final := by
  refine ⟨fun a _=>congrFun h.memory a,?_,?_⟩
  · intro i hi
    exact h.indices i (by rcases hi with ⟨h0,h104,h106,h107,h910⟩;omega)
      (by rcases hi with ⟨h0,h104,h106,h107,h910⟩;omega) hi.2.2.1
  · intro i hi
    exact h.reals i hi.1 hi.2

theorem scalar_cache {original initial final : MachineState} (h : Cache original initial)
    (k : NLARootOldPoleInitialScalar.Result initial final) : Cache original final :=
  h.transfer (fun i hi hj=>k.indices i (by omega) (by right;omega) (by right;omega))

theorem flat_frame {lower upper : ℕ} {initial final : MachineState}
    (h : NLARootSeedFlatVector.Result initial final)
    (hl : lower ≤ initial.indices 31) (hu : final.indices 31 ≤ upper) : Frame lower upper initial final := by
  refine Frame.of_kernel hl hu h.memory ?_ ?_
  · intro i hi
    exact h.high_indices i hi.1 hi.2.1 (by rcases hi with ⟨h0,h104,h106,h107,h910⟩;omega)
      (by rcases hi with ⟨h0,h104,h106,h107,h910⟩;omega)
  · intro i hi
    exact h.reals i hi.1 (by rcases hi with ⟨h79,h106⟩;omega)

theorem flat_cache {original initial final : MachineState} (h : Cache original initial)
    (k : NLARootSeedFlatVector.Result initial final) : Cache original final :=
  h.transfer (fun i hi hj=>k.high_indices i (by omega) (by right;omega) (by omega) (by omega))

theorem core_frame {lower upper : ℕ} (initial : MachineState)
    (hl : lower ≤ initial.indices 31) (hu : initial.indices 31+2 ≤ upper) :
    Frame lower upper initial (NLARootOldPoleCoreScalar.computed initial) := by
  refine Frame.of_kernel hl hu (NLARootOldPoleCoreScalar.computed_memory_frame initial) ?_ ?_
  · intro i hi
    exact NLARootOldPoleCoreScalar.computed_index_frame initial i (by rcases hi with ⟨h0,h104,h106,h107,h910⟩;omega)
      (by rcases hi with ⟨h0,h104,h106,h107,h910⟩;omega) (by rcases hi with ⟨h0,h104,h106,h107,h910⟩;omega)
      (by rcases hi with ⟨h0,h104,h106,h107,h910⟩;omega) (by rcases hi with ⟨h0,h104,h106,h107,h910⟩;omega)
  · intro i hi
    exact NLARootOldPoleCoreScalar.computed_real_frame initial i (by rcases hi with ⟨h79,h106⟩;omega)

theorem core_cache {original initial : MachineState} (h : Cache original initial) :
    Cache original (NLARootOldPoleCoreScalar.computed initial) :=
  h.transfer (fun i hi hj=>NLARootOldPoleCoreScalar.computed_index_frame initial i
    (by omega) (by omega) (by omega) (by omega) (by omega))

theorem direction_frame {lower upper : ℕ} {initial final : MachineState}
    (h : NLARootOldPoleDirectionProducts.Result initial final)
    (hl : lower ≤ initial.indices 31) (hu : final.indices 31 ≤ upper) : Frame lower upper initial final := by
  refine Frame.of_kernel hl hu h.memory ?_ ?_
  · intro i hi
    exact h.high_indices i hi.1 hi.2.1 (by rcases hi with ⟨h0,h104,h106,h107,h910⟩;omega)
      (by rcases hi with ⟨h0,h104,h106,h107,h910⟩;omega) (by rcases hi with ⟨h0,h104,h106,h107,h910⟩;omega)
  · intro i hi
    exact h.reals i (by rcases hi with ⟨h79,h106⟩;omega)

theorem direction_cache {original initial final : MachineState} (h : Cache original initial)
    (k : NLARootOldPoleDirectionProducts.Result initial final) : Cache original final :=
  h.transfer (fun i hi hj=>k.high_indices i (by omega) (by right;omega) (by omega) (by omega) (by omega))

theorem outer_frame {q R lower upper : ℕ} {initial final : MachineState}
    (h : NLARootOldPoleOuterAllocated.Result q R initial final)
    (hl : lower ≤ initial.indices 31) (hu : final.indices 31 ≤ upper) : Frame lower upper initial final := by
  refine Frame.of_kernel hl hu h.memory ?_ ?_
  · intro i hi
    exact h.indices i (by rcases hi with ⟨h0,h104,h106,h107,h910⟩;omega) (by rcases hi with ⟨h0,h104,h106,h107,h910⟩;omega)
  · intro i hi
    exact h.reals i (by rcases hi with ⟨h79,h106⟩;omega)

theorem outer_cache {q R : ℕ} {original initial final : MachineState} (h : Cache original initial)
    (k : NLARootOldPoleOuterAllocated.Result q R initial final) : Cache original final :=
  h.transfer (fun i hi hj=>k.indices i (by omega) (by right;omega))

theorem update_frame {lower upper : ℕ} {initial final : MachineState}
    (h : NLARootOldPoleUpdateExecution.Result initial final)
    (hl : lower ≤ initial.indices 31) (hu : final.indices 31 ≤ upper) : Frame lower upper initial final := by
  refine Frame.of_kernel hl hu h.memory ?_ ?_
  · intro i hi
    exact h.indices i (by rcases hi with ⟨h0,h104,h106,h107,h910⟩;omega) (by rcases hi with ⟨h0,h104,h106,h107,h910⟩;omega)
  · intro i hi
    exact h.reals i (by rcases hi with ⟨h79,h106⟩;omega)

theorem update_cache {original initial final : MachineState} (h : Cache original initial)
    (k : NLARootOldPoleUpdateExecution.Result initial final) : Cache original final :=
  h.transfer (fun i hi hj=>k.indices i (by omega) (by right;omega))

theorem ssa_frame (lower upper : ℕ) (args : List Assignment) (s : MachineState)
    (ha : args∈[saveAssignments,publishAssignments]) : Frame lower upper s (run args s) := by
  have hw:∀ a,a∈args → ¬StableIndex (destination a) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · intro a hm hs
      have hb:=of_decide_eq_true ((List.all_eq_true.mp save_regions) a hm)
      rcases hs with ⟨h0,h104,h106,h107,h910⟩
      omega
    · intro a hm hs
      have hb:=of_decide_eq_true ((List.all_eq_true.mp publish_regions) a hm)
      rcases hs with ⟨h0,h104,h106,h107,h910⟩
      omega
  refine ⟨fun a _=>congrFun (run_memory args s) a,?_,fun i _=>congrFun (run_reals args s) i⟩
  intro i hi
  apply run_index_outside
  intro a hm he
  exact hw a hm (he ▸ hi)

end NLARootOldPoleInitialRuntimeState
end
