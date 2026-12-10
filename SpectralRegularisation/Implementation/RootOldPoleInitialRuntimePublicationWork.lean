module

public import SpectralRegularisation.Implementation.RootOldPoleInitialRuntimeValuesWork
public import SpectralRegularisation.Implementation.RootOldPoleInitialRuntimeFramesWork

@[expose] public section

/-! Exact final ABI publication and restored original metadata. The result
is a concrete run of the fixed 23-assignment publisher, with no cache-value
premise: its cache is derived from the internally executed full pipeline. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleInitialRuntimePublication
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootOldPoleInitialRuntimeProgram NLARootOldPoleInitialRuntimeCache
  NLARootOldPoleInitialRuntimeState NLARootOldPoleInitialRuntimePipeline
  NLARootOldPoleInitialRuntimeValues NLARootOldPoleInitialRuntimeFrames
  NLARootOldPoleInitialRuntime

def published (updated : MachineState) : MachineState := run publishAssignments {updated with pc:=0}

structure Metadata (q R : ℕ) (initial final : MachineState) : Prop where
  dimension : final.indices 0=initial.indices 0
  width : final.indices 1=1
  nodes_pointer : final.indices 15=initial.indices 91081
  core_pointer : final.indices 16=initial.indices 31+4*initial.indices 0
  core_publication : final.indices 16=final.indices 106160
  right_flat_pointer : final.indices 17=initial.indices 31+2*initial.indices 0
  left_flat_pointer : final.indices 18=final.indices 17
  flat_publication : final.indices 17=final.indices 91092
  right_basis_pointer : final.indices 19=initial.indices 91088
  left_basis_pointer : final.indices 20=initial.indices 91089
  matrix_pointer : final.indices 21=newMatrixPointer q R (initial.indices 0) (initial.indices 31)
  matrix_publication : final.indices 21=final.indices 106400
  frontier : final.indices 31=arenaEnd q R (initial.indices 0) (initial.indices 31)
  bits : final.indices 4500=initial.indices 4500
  metadata : ∀ i,22 ≤ i → i ≤ 35 → i≠31 → final.indices i=initial.indices i

theorem memory (updated : MachineState) : (published updated).memory=updated.memory :=
  run_memory publishAssignments {updated with pc:=0}

theorem reals (updated : MachineState) : (published updated).registers=updated.registers :=
  run_reals publishAssignments {updated with pc:=0}

theorem high_index (updated : MachineState) (i : ℕ) (hi : 90000 ≤ i) :
    (published updated).indices i=updated.indices i := publish_frame {updated with pc:=0} i (Or.inl hi)

theorem frontier (updated : MachineState) : (published updated).indices 31=updated.indices 31 :=
  publish_frame {updated with pc:=0} 31 (Or.inr rfl)

variable {q R : ℕ} {initial saved scalar flat core direction outer updated : MachineState}

theorem metadata (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    Metadata q R initial (published updated) := by
  have hc:=cache_reset (private_cache h)
  have hExternal:=NLARootOldPoleInitialRuntimeFrames.external_frame h
  have hCorePointer:=NLARootOldPoleInitialRuntimeFrames.core_pointer h
  have hQPointer:=NLARootOldPoleInitialRuntimeFrames.q_pointer h
  have hMatrixPointer:=NLARootOldPoleInitialRuntimeFrames.matrix_pointer h
  rcases publish_values hc with ⟨h0,h1,h15,h16,h17,h18,h19,h20,h21⟩
  refine ⟨h0,h1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact h15.trans (hExternal.indices 91081 (by unfold StableIndex;decide))
  · exact h16.trans hCorePointer
  · exact h16.trans (high_index updated 106160 (by decide)).symm
  · exact h17.trans hQPointer
  · exact h18.trans h17.symm
  · exact h17.trans (high_index updated 91092 (by decide)).symm
  · exact h19.trans (hExternal.indices 91088 (by unfold StableIndex;decide))
  · exact h20.trans (hExternal.indices 91089 (by unfold StableIndex;decide))
  · exact h21.trans hMatrixPointer
  · exact h21.trans (high_index updated 106400 (by decide)).symm
  · exact (frontier updated).trans h.frontier
  · exact publish_metadata hc 4500 (by simp [protectedIndices])
  · intro i hi hj h31
    apply publish_metadata hc i
    interval_cases i <;> first | omega | simp [protectedIndices]

theorem external_frame (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    Frame (initial.indices 31) ((published updated).indices 31) initial (published updated) := by
  have hFirst:=NLARootOldPoleInitialRuntimeFrames.external_frame h
  have hLast:Frame (initial.indices 31) (updated.indices 31) updated (published updated):=
    Frame.of_reset_initial (ssa_frame _ _ publishAssignments {updated with pc:=0} (by simp))
  rw [frontier updated]
  exact hFirst.trans hLast

theorem scalar_values (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    NLARootOldPoleInitialScalar.Values initial (published updated) :=
  (NLARootOldPoleInitialRuntimeValues.scalar_values h).transfer
    (fun i _=>congrFun (reals updated) i)

end NLARootOldPoleInitialRuntimePublication
end
