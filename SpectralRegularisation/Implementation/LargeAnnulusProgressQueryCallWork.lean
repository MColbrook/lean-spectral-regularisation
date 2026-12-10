module

public import SpectralRegularisation.Implementation.LargeAnnulusQueryCallWork
public import SpectralRegularisation.Implementation.AnnulusCountNormalizedProgressUniformWork

@[expose] public section

/-! The actual first/offset query call with the proved positive-lower path
postcondition. Reuses the unchanged query_call proof architecture, and the
independently reviewed proof-only strengthening by /root/lemma_scope.
There is no instruction or runtime-input change. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusProgressQueryCall
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLALargeAnnulusIterationProgram NLALargeAnnulusQueryCall NLAAnnulusCountNormalizedOutcome
  NLAAnnulusTargetCounts NLARootRadiusEndpointContract NLARootRadiusEndpoints
open scoped BigOperators

theorem query_call_with_progress (radix b m B source arena : ℕ) (hb : b=0 ∨ b=2 ∨ b=4)
    (hRadix : 2 ≤ radix) (hm : 2 ≤ m)
    (p : ℂ[X]) (c : ℂ) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1) (hCentreBound : ‖c‖ ≤ 16)
    (hSeparate : source+2*(m+1) ≤ arena) (initial : MachineState)
    (hpc : initial.pc=address radix b) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena) (hB : initial.indices 197=B)
    (hCentre : (⟨initial.registers 0,initial.registers 1⟩ : ℂ)=c)
    (hWords : ∀ i < m+1, readComplex initial.memory source i=p.coeff i) :
    ∃ roots : Fin m → ℂ, ∃ ticks final,
      execute (iterationProgram radix) ticks initial=some final ∧ ticks ≤ queryClock radix m B+1 ∧
      QueryFacts radix m B source arena p roots c initial final ∧ final.pc=nextAddress radix b final ∧
      (∀ i, 252 ≤ i → i≠4600 → i≠4601 → final.registers i=initial.registers i) ∧
      (final.indices 3=0 → 0<final.memory
        ((NLAPolynomialRadiiExecution.outputLayout radix m B (arena+2*(m+1))).leftBase+
          (targetLower m-1))) := by
  obtain ⟨roots,hFactor,hOrder,hUnit,ticks,result,hRun,hHalt,hPc,hClock,
    hG,hH,hLeft,hRight,hCache,hSaved,hSpec,hMonoL,hMonoU,hOriginal,hMemory,hIndices,hReals,hOutcome,hPath⟩:=
    NLAAnnulusCountNormalizedProgressUniform.uniformProgram_correct radix m B source arena hRadix hm
      p c hMonic hDegree hDisk hCentreBound hSeparate {initial with pc:=0} rfl
      hM hSource hArena hB hCentre hWords
  have hBlock : block radix b=call radix b (NLAAnnulusCountNormalizedUniformProgram.uniformProgram radix) := by
    rcases hb with rfl|rfl|rfl <;> rfl
  let final:=returned radix b result
  refine ⟨roots,ticks+1,final,execute_call radix b _ (by omega) hBlock initial result hpc ticks hRun hHalt,
    ?_,?_,rfl,?_,?_⟩
  · simpa only [queryClock] using Nat.add_le_add_right hClock 1
  · refine ⟨hFactor,hOrder,hUnit,hLeft,hRight,
      NLAAnnulusQuerySetup.Cache.transfer _ _ _ _ _ _ hCache (fun _ _ => rfl),
      hSaved,hSpec,hMonoL,hMonoU,hG,hH,hOriginal,hMemory,?_,?_,?_⟩
    · intro i hi
      exact hIndices i (Or.inr (by omega))
    · intro i hi
      exact hReals i (by omega) (by omega) (by omega)
    · change GeometricOutcome m B (targetLower m) (targetUpper m) (fun i => ‖roots i-c‖)
        (max (1+‖c‖) (4*threshold B)) result
      exact hOutcome
  · intro i hi h4600 h4601
    exact hReals i hi h4600 h4601
  · exact hPath

end NLALargeAnnulusProgressQueryCall
end
