module

/- Controlled fork of ROOT frozen continuation proof, reusing original
   query/geometry mathematics with attribution and zero duplicate credit.
   The new tail-specific return derives count1 for both circle paths.
   Complete actual continuation from the computed raw-query state. Neither
   positive shell-start nor psi nor prepared scan g/h is supplied: the count
   proves positivity, and charged code computes and loads the remaining words.
   The later whole-program theorem derives every query premise from raw p. -/
public import SpectralRegularisation.Implementation.AnnulusCountNormalizedOutcomeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusCountNormalizedFromQuery
open DeterministicSpectralRegularisation NLAAnnulusCountNormalizedProgram NLAAnnulusCountNormalizedControl
  NLAAnnulusCountNormalizedTail NLAAnnulusCountNormalizedOutcome NLAAnnulusQueryClassification
  NLARootRadiusEndpointContract NLARootRadiusEndpoints NLAAnnulusInterval
  NLAAnnulusQueryNumerics

theorem triage_from_query (radix m B g h left right k j : ℕ) (hm : 2 ≤ m)
    (hg : 1 ≤ g) (hgh : g ≤ h) (hhm : h < m) (hkm : k ≤ m) (hjk : j ≤ k)
    (roots : Fin m → ℂ) (c : ℂ) (hRoots : ∀ i, ‖roots i‖ ≤ 1)
    (s : MachineState) (hpc : s.pc=address radix 1) (hCount : s.indices 0=m)
    (hK : s.indices 1=k) (hG : s.indices 4401=g) (hH : s.indices 4402=h)
    (hZero : s.indices 4609=0) (hLeft : s.indices 15=left) (hRight : s.indices 16=right)
    (hSpec : ∀ i, EndpointSpec m B ‖roots i-c‖ (s.memory (left+i.val)) (s.memory (right+i.val)))
    (hMonoL : Monotone (fun i : Fin m => s.memory (left+i.val)))
    (hMonoU : Monotone (fun i : Fin m => s.memory (right+i.val)))
    (hLower : ∀ i : Fin m, i.val < k → s.memory (right+i.val) < inner m j (threshold B))
    (hUpper : ∀ i : Fin m, k ≤ i.val → outer m j (threshold B) < s.memory (left+i.val))
    (hSplit : ∀ i : Fin m, ‖roots i-c‖ < NLAAnnulusScanClient.midpoint m j (threshold B) ↔ i.val < k)
    (hZeroPrefix : ∀ cut ≤ m, (∀ i : Fin m, i.val < cut → s.memory (left+i.val)=0) → cut ≤ k)
    (hValue : s.registers 2=NLAAnnulusScanClient.midpoint m j (threshold B)) :
    ∃ ticks final, execute (triageProgram radix) ticks s=some final ∧
      Halted (triageProgram radix) final ∧ final.pc=address radix 5 ∧
      ticks ≤ 9*(h+1-g)+33 ∧ final.memory=s.memory ∧
      final.indices 15=left ∧ final.indices 16=right ∧
      (∀ i, 20 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) ∧
      GeometricOutcome m B g h (fun i => ‖roots i-c‖)
        (max (1+‖c‖) (4*threshold B)) final := by
  obtain ⟨classTicks,tag,hClassClock,hClass,hCases⟩ :=
    classify_call radix k g h hgh s hpc hK hG hH hZero
  let classified := branchReturned radix tag s
  obtain ⟨hClassMemoryRaw,hClassReals,hClassFlag,hClassIndices⟩ := branchReturned_frames radix tag s
  have hClassMemory : classified.memory=s.memory := hClassMemoryRaw
  have hClassLeft : classified.indices 15=left := (hClassIndices 15 (by decide)).trans hLeft
  have hClassRight : classified.indices 16=right := (hClassIndices 16 (by decide)).trans hRight
  have hClassK : classified.indices 1=k := (hClassIndices 1 (by decide)).trans hK
  have hClassValue : classified.registers 2=NLAAnnulusScanClient.midpoint m j (threshold B) :=
    (congrFun hClassReals 2).trans hValue
  have finish (tailTicks : ℕ) (result : MachineState)
      (hRun : execute (triageProgram radix) tailTicks classified=some result)
      (hHalt : Halted (triageProgram radix) result) (hPc : result.pc=address radix 5)
      (hClock : tailTicks ≤ 9*(h+1-g)+28) (hMemory : result.memory=classified.memory)
      (hL : result.indices 15=left) (hR : result.indices 16=right)
      (hIndices : ∀ i, 20 ≤ i → result.indices i=classified.indices i)
      (hReals : ∀ i, 9 ≤ i → result.registers i=classified.registers i)
      (hOutcome : GeometricOutcome m B g h (fun i => ‖roots i-c‖)
        (max (1+‖c‖) (4*threshold B)) result) :
      ∃ ticks final, execute (triageProgram radix) ticks s=some final ∧
        Halted (triageProgram radix) final ∧ final.pc=address radix 5 ∧
        ticks ≤ 9*(h+1-g)+33 ∧ final.memory=s.memory ∧
        final.indices 15=left ∧ final.indices 16=right ∧
        (∀ i, 20 ≤ i → final.indices i=s.indices i) ∧
        (∀ i, 9 ≤ i → final.registers i=s.registers i) ∧
        GeometricOutcome m B g h (fun i => ‖roots i-c‖)
          (max (1+‖c‖) (4*threshold B)) final := by
    refine ⟨classTicks+tailTicks,result,?_,hHalt,hPc,by omega,hMemory.trans hClassMemory,hL,hR,?_,?_,hOutcome⟩
    · rw [execute_add,hClass,Option.bind_some]
      exact hRun
    · intro i hi
      exact (hIndices i hi).trans (hClassIndices i (by omega))
    · intro i hi
      exact (hReals i hi).trans (congrFun hClassReals i)
  rcases hCases with ⟨hTag,hTicks,hSmall⟩|⟨hTag,hTicks,hgk,hkh⟩|⟨hTag,hTicks,hLarge⟩
  · subst tag
    have hSpecClass : ∀ i, EndpointSpec m B ‖roots i-c‖
        (classified.memory (left+i.val)) (classified.memory (right+i.val)) := by
      simpa only [hClassMemory] using hSpec
    have hMonoLClass : Monotone (fun i : Fin m => classified.memory (left+i.val)) := by
      simpa only [hClassMemory] using hMonoL
    have hMonoUClass : Monotone (fun i : Fin m => classified.memory (right+i.val)) := by
      simpa only [hClassMemory] using hMonoU
    have hZeroClass : ∀ cut ≤ m,
        (∀ i : Fin m, i.val < cut → classified.memory (left+i.val)=0) → cut ≤ k := by
      simpa only [hClassMemory] using hZeroPrefix
    have hPositive := query_count_forces_positive_start m B g k left right hg (by omega)
      hSmall (fun i => ‖roots i-c‖) classified.memory hSpecClass hMonoLClass hZeroClass
    have hCap := endpoint_lower_cap m B roots c hRoots
      (fun i => classified.memory (left+i.val)) (fun i => classified.memory (right+i.val)) hSpecClass
    obtain ⟨ticks,result,hRun,hHalt,hPc,hClock,hMemory,hL,hR,hIndices,hReals,hOutcome,hPhysical⟩ :=
      tail_from_arrays radix m B g h left right hm hg hgh hhm (fun i => ‖roots i-c‖)
        classified (branchReturned_small_pc radix s) ((hClassIndices 0 (by decide)).trans hCount)
        ((hClassIndices 4401 (by decide)).trans hG) ((hClassIndices 4402 (by decide)).trans hH)
        ((hClassIndices 4609 (by decide)).trans hZero) hClassLeft hClassRight
        hSpecClass hMonoLClass hMonoUClass hPositive (1+‖c‖) hCap
    exact finish ticks result hRun hHalt hPc hClock hMemory hL hR hIndices hReals
      (array_outcome_to_geometric m B g h (fun i => ‖roots i-c‖) (1+‖c‖)
        (max (1+‖c‖) (4*threshold B)) (le_max_left _ _) result hOutcome hPhysical)
  · subst tag
    have hPc : classified.pc=address radix 5 := branchReturned_positive_pc radix 1 s (by decide)
    have hOutcome := balanced_query_outcome m B g h k j hm hgk hkh hkm hjk
      (fun i => ‖roots i-c‖) (fun i => s.memory (left+i.val)) (fun i => s.memory (right+i.val))
      hSpec hLower hUpper hSplit classified hClassFlag hClassK hClassValue
      (max (1+‖c‖) (4*threshold B)) (le_max_right _ _)
    exact finish 0 classified rfl (program_halted radix classified hPc) hPc (by omega) rfl
      hClassLeft hClassRight (by intro i hi;rfl) (by intro i hi;rfl) hOutcome
  · subst tag
    have hPc : classified.pc=address radix 5 := branchReturned_positive_pc radix 2 s (by decide)
    have hOutcome := large_query_outcome m B g h k j hm hLarge hkm hjk
      (fun i => ‖roots i-c‖) (fun i => s.memory (left+i.val)) (fun i => s.memory (right+i.val))
      hSpec hLower hUpper hSplit classified hClassFlag hClassK hClassValue
      (max (1+‖c‖) (4*threshold B))
    exact finish 0 classified rfl (program_halted radix classified hPc) hPc (by omega) rfl
      hClassLeft hClassRight (by intro i hi;rfl) (by intro i hi;rfl) hOutcome

end NLAAnnulusCountNormalizedFromQuery
end
