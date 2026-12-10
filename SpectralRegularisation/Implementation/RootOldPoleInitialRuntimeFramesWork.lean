module

public import SpectralRegularisation.Implementation.RootOldPoleInitialRuntimePipelineWork
public import SpectralRegularisation.Implementation.RootOldPoleInitialRuntimeStateWork

@[expose] public section

/-! Physical prefix/frame transports across the entire fresh allocation.
All spans below are consequences of the actual stage allocation equations. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleInitialRuntimeFrames
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootOldPoleInitialRuntimeProgram NLARootOldPoleInitialRuntimeCache
  NLARootOldPoleInitialRuntimeState NLARootOldPoleInitialRuntimePipeline
  NLARootOldPoleInitialRuntime

variable {q R : ℕ} {initial saved scalar flat core direction outer updated : MachineState}

theorem external_frame (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    Frame (initial.indices 31) (updated.indices 31) initial updated := by
  rcases h.frontier_order with ⟨o1,o2,o3,o4,o5,o6⟩
  have hSaved:Frame (initial.indices 31) (updated.indices 31) initial saved:=by
    rw [h.save]
    exact Frame.of_reset_initial (ssa_frame _ _ saveAssignments {initial with pc:=0} (by simp))
  have hScalar:Frame (initial.indices 31) (updated.indices 31) saved scalar:=
    Frame.of_reset_initial (scalar_frame h.scalar_result)
  have hFlat:Frame (initial.indices 31) (updated.indices 31) scalar flat:=
    Frame.of_reset_initial (flat_frame h.flat_result o1 (o3.trans (o4.trans (o5.trans o6))))
  have hCoreStep:core.indices 31=flat.indices 31+2:=by
    rw [h.core_eq]
    exact (NLARootOldPoleCoreScalar.computed_core {flat with pc:=0}).2.1
  have hCore:Frame (initial.indices 31) (updated.indices 31) flat core:=by
    rw [h.core_eq]
    exact Frame.of_reset_initial (core_frame {flat with pc:=0} (o1.trans o2)
      (by rw [←hCoreStep];exact o4.trans (o5.trans o6)))
  have hDirection:Frame (initial.indices 31) (updated.indices 31) core direction:=
    Frame.of_reset_initial (direction_frame h.direction_result (o1.trans (o2.trans o3)) (o5.trans o6))
  have hOuter:Frame (initial.indices 31) (updated.indices 31) direction outer:=
    Frame.of_reset_initial (outer_frame h.outer_result (o1.trans (o2.trans (o3.trans o4))) o6)
  have hUpdate:Frame (initial.indices 31) (updated.indices 31) outer updated:=
    Frame.of_reset_initial (update_frame h.update_result (o1.trans (o2.trans (o3.trans (o4.trans o5)))) (le_refl _))
  exact hSaved.trans (hScalar.trans (hFlat.trans (hCore.trans (hDirection.trans (hOuter.trans hUpdate)))))

theorem post_outer_prefix (h : Pipeline q R initial saved scalar flat core direction outer updated)
    (a : ℕ) (ha : a < outer.indices 31) : updated.memory a=outer.memory a :=
  h.update_result.memory a (Or.inl ha)

theorem post_direction_prefix (h : Pipeline q R initial saved scalar flat core direction outer updated)
    (a : ℕ) (ha : a < direction.indices 31) : updated.memory a=direction.memory a := by
  have ho:=h.frontier_order.2.2.2.2.1
  exact (post_outer_prefix h a (lt_of_lt_of_le ha ho)).trans (h.outer_result.memory a (Or.inl ha))

theorem post_core_prefix (h : Pipeline q R initial saved scalar flat core direction outer updated)
    (a : ℕ) (ha : a < core.indices 31) : updated.memory a=core.memory a := by
  have hd:=h.frontier_order.2.2.2.1
  exact (post_direction_prefix h a (lt_of_lt_of_le ha hd)).trans (h.direction_result.memory a (Or.inl ha))

theorem post_flat_prefix (h : Pipeline q R initial saved scalar flat core direction outer updated)
    (a : ℕ) (ha : a < flat.indices 31) : updated.memory a=flat.memory a := by
  have hc:=h.frontier_order.2.2.1
  have he:core.memory a=flat.memory a:=by
    rw [h.core_eq]
    exact NLARootOldPoleCoreScalar.computed_memory_frame {flat with pc:=0} a (Or.inl ha)
  exact (post_core_prefix h a (lt_of_lt_of_le ha hc)).trans he

theorem post_core_real (h : Pipeline q R initial saved scalar flat core direction outer updated)
    (r : ℕ) (hr : 9 ≤ r) : updated.registers r=core.registers r :=
  (h.update_result.reals r hr).trans ((h.outer_result.reals r hr).trans (h.direction_result.reals r (by omega)))

theorem scale_constant (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    updated.registers 106150=flat.registers 106150 := by
  rw [post_core_real h 106150 (by decide),h.core_eq]
  exact NLARootOldPoleCoreScalar.computed_real_frame {flat with pc:=0} 106150 (by left;decide)

theorem q_pointer (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    updated.indices 91092=initial.indices 31+2*initial.indices 0 := by
  have hk:core.indices 91092=flat.indices 91092:=by
    rw [h.core_eq]
    exact NLARootOldPoleCoreScalar.computed_index_frame {flat with pc:=0} 91092
      (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [h.update_result.indices 91092 (by decide) (by left;decide),
    h.outer_result.indices 91092 (by decide) (by left;decide),
    h.direction_result.high_indices 91092 (by decide) (by left;decide) (by decide) (by decide) (by decide),
    hk,h.flat_result.q_pointer]
  exact congrArg₂ (fun a b=>a+2*b) h.scalar_frontier h.scalar_dimension

theorem core_pointer (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    updated.indices 106160=initial.indices 31+4*initial.indices 0 := by
  have hk:core.indices 106160=flat.indices 31:=by
    rw [h.core_eq]
    exact (NLARootOldPoleCoreScalar.computed_core {flat with pc:=0}).1
  rw [h.update_result.indices 106160 (by decide) (by left;decide),
    h.outer_result.indices 106160 (by decide) (by left;decide),
    h.direction_result.high_indices 106160 (by decide) (by right;decide) (by decide) (by decide) (by decide),hk]
  exact h.flat_frontier

theorem matrix_pointer (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    updated.indices 106400=newMatrixPointer q R (initial.indices 0) (initial.indices 31) :=
  h.update_result.output_pointer.trans h.outer_frontier

theorem core_scalar (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    updated.registers 106165=updated.registers 106134*updated.registers 106102*
      updated.registers 106103*(updated.registers 106150)^2 := by
  rw [post_core_real h 106165 (by decide),post_core_real h 106134 (by decide),
    post_core_real h 106102 (by decide),post_core_real h 106103 (by decide),post_core_real h 106150 (by decide)]
  rw [h.core_eq,(NLARootOldPoleCoreScalar.computed_core {flat with pc:=0}).2.2.1]
  rw [NLARootOldPoleCoreScalar.computed_real_frame {flat with pc:=0} 106134 (by left;decide),
    NLARootOldPoleCoreScalar.computed_real_frame {flat with pc:=0} 106102 (by left;decide),
    NLARootOldPoleCoreScalar.computed_real_frame {flat with pc:=0} 106103 (by left;decide),
    NLARootOldPoleCoreScalar.computed_real_frame {flat with pc:=0} 106150 (by left;decide)]
  rfl

end NLARootOldPoleInitialRuntimeFrames
end
