module

public import SpectralRegularisation.Implementation.RootOldPoleInitialRuntimePipelineWork
public import SpectralRegularisation.Implementation.RootOldPoleInitialRuntimeStateWork

@[expose] public section

/-! Exact scalar and private-cache meanings survive every subsequent
physical stage. The statements use opaque historical stage results only;
the raw endpoint constructs those results by actual ordinary execution. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleInitialRuntimeValues
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLARootOldPoleInitialRuntimeProgram NLARootOldPoleInitialRuntimeCache
  NLARootOldPoleInitialRuntimeState NLARootOldPoleInitialRuntimePipeline

theorem scalar_initial_transfer {initial before final : MachineState}
    (h : NLARootOldPoleInitialScalar.Values before final)
    (hn : before.indices 0=initial.indices 0) (hL : before.indices 91010=initial.indices 91010)
    (hX : before.indices 91088=initial.indices 91088) (hY : before.indices 91089=initial.indices 91089)
    (hm : before.memory=initial.memory) (hd : before.registers 90000=initial.registers 90000)
    (hr : before.registers 106180=initial.registers 106180) :
    NLARootOldPoleInitialScalar.Values initial final := by
  have hA:=h.alpha
  rw [hm,hX,hn] at hA
  have hB:=h.beta
  rw [hm,hY,hn] at hB
  have hE:=h.eta
  unfold NLARootOldPoleEtaMinimum.eta at hE
  rw [hd,hn,hL] at hE
  have hG:=h.lower_bound
  unfold NLARootOldPoleParameterExecution.paperG0 at hG
  rw [hd,hn] at hG
  have hP:=h.circle_power
  rw [hn] at hP
  refine ⟨h.incoming_radius.trans hr,hA,hB,hE,?_,h.radius_positive,?_,h.radius_le_eta,hG,hP,?_⟩
  · rw [←hr]
    exact h.radius
  · rw [←hr]
    exact h.radius_le_input
  · rw [←hn]
    exact h.sigma

theorem cache_reset {initial current : MachineState} (h : Cache initial current) :
    Cache initial {current with pc:=0} := ⟨h.zero,h.dimension,h.frontier,h.metadata⟩

variable {q R : ℕ} {initial saved scalar flat core direction outer updated : MachineState}

theorem scalar_values (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    NLARootOldPoleInitialScalar.Values initial updated := by
  have hs:NLARootOldPoleInitialScalar.Values initial scalar := by
    apply scalar_initial_transfer h.scalar_result.values h.saved_dimension
    · rw [h.save]
      exact save_frame {initial with pc:=0} 91010 (by left;decide)
    · rw [h.save]
      exact save_frame {initial with pc:=0} 91088 (by left;decide)
    · rw [h.save]
      exact save_frame {initial with pc:=0} 91089 (by left;decide)
    · rw [h.save]
      exact run_memory saveAssignments {initial with pc:=0}
    · rw [h.save]
      exact congrFun (run_reals saveAssignments {initial with pc:=0}) 90000
    · rw [h.save]
      exact congrFun (run_reals saveAssignments {initial with pc:=0}) 106180
  have hf:NLARootOldPoleInitialScalar.Values initial flat := hs.transfer (by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    exact h.flat_result.reals i (by omega) (by omega))
  have hc:NLARootOldPoleInitialScalar.Values initial core := by
    rw [h.core_eq]
    apply hf.transfer
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    exact NLARootOldPoleCoreScalar.computed_real_frame {flat with pc:=0} i (by omega)
  have hd:NLARootOldPoleInitialScalar.Values initial direction := hc.transfer (by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    exact h.direction_result.reals i (by omega))
  have ho:NLARootOldPoleInitialScalar.Values initial outer := hd.transfer (by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    exact h.outer_result.reals i (by omega))
  exact ho.transfer (by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    exact h.update_result.reals i (by omega))

theorem private_cache (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    Cache initial updated := by
  have hs:Cache initial saved := by
    rw [h.save]
    exact {save_cache {initial with pc:=0} with}
  have hScalar:=scalar_cache (cache_reset hs) h.scalar_result
  have hFlat:=flat_cache (cache_reset hScalar) h.flat_result
  have hCore:Cache initial core := by
    rw [h.core_eq]
    exact core_cache (cache_reset hFlat)
  have hDirection:=direction_cache (cache_reset hCore) h.direction_result
  have hOuter:=outer_cache (cache_reset hDirection) h.outer_result
  exact update_cache (cache_reset hOuter) h.update_result

end NLARootOldPoleInitialRuntimeValues
end
