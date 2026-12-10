module

public import SpectralRegularisation.Implementation.IndividualPhysicalSignsSourceProgramWork
public import SpectralRegularisation.Implementation.MemoryBaseCompilerExecutionWork

@[expose] public section

/-! Exact doubled physical execution of the attributed actual marshaller
and true dyadic sign program. Conventional arrays are an intermediate
caller contract, not an externally assumed Main oracle. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualPhysicalSigns
open DeterministicSpectralRegularisation NLAMemoryBaseCompiler
open scoped BigOperators Matrix.Norms.L2Operator

theorem translated_signs {n B : ℕ} (hn : 1 ≤ n)
    (X Y : CMatrix n) (hYX : Y*X=1) (weights : Fin n → ℝ)
    (hWeights : ∀ i,0 ≤ weights i) (initial : MachineState)
    (hp : initial.pc=0) (hBase : initial.indices 110900=B)
    (hInput : ConventionalSignInputs false weights (fun i j=>Y i j) (fun i j=>X j i)
      (virtualLeft n) (virtualRight n) (virtualWeights n) (logicalView B initial)) :
    ∃ (k ticks : ℕ) (logicalFinal physicalFinal : MachineState),
      execute translatedProgram (2*ticks) initial=some physicalFinal ∧
      Halted translatedProgram physicalFinal ∧
      StateRel 110900 110901 B logicalFinal physicalFinal ∧
      (∀ address,address < B → physicalFinal.memory address=initial.memory address) ∧
      (∀ address,scaledOutputBase n n+2*n ≤ address →
        physicalFinal.memory (B+address)=initial.memory (B+address)) ∧
      (∀ r,24 ≤ r → r≠110900 → r≠110901 →
        physicalFinal.indices r=initial.indices r) ∧
      ComputedSignDirections true weights (fun j i=>Y i j) (fun j i=>X j i) logicalFinal.memory k ∧
      (2^k)^2 < 4*n ∧
      ‖storedOutputDirection n logicalFinal.memory (scaledOutputBase n n)‖ ≤ 1/2 ∧
      ‖storedOutputDirection n logicalFinal.memory (scaledOutputBase n n+n)‖ ≤ 1/2 ∧
      ((∑ i,weights i)/25 ≤ ∑ i,if ‖basisProjector X Y i‖/(64*(n:ℝ)) ≤
        ‖projectorOverlap (basisProjector X Y i)
          (storedOutputDirection n logicalFinal.memory (scaledOutputBase n n))
          (storedOutputDirection n logicalFinal.memory (scaledOutputBase n n+n))‖
        then weights i else 0) ∧
      ticks ≤ 1700*n^2 := by
  have hMarshal (z : ℂ) : marshalComplex 1 z=z := by
    apply Complex.ext <;> simp [marshalComplex]
  have hLeft : ∀ i : Fin n,0 < ∑ j : Fin n,Complex.normSq (marshalComplex 1 (Y i j)) := by
    intro i
    simpa [hMarshal,signEnergy,leftSignCoefficients,List.sum_ofFn] using (basis_sign_energies_pos X Y hYX i).1
  have hRight : ∀ i : Fin n,0 < ∑ j : Fin n,Complex.normSq (marshalComplex 1 (X j i)) := by
    intro i
    simpa [hMarshal,signEnergy,rightSignCoefficients,List.sum_ofFn] using (basis_sign_energies_pos X Y hYX i).2
  obtain ⟨k,ticks,logicalFinal,he,hh,hComputed,hMemory,hIndices,hTicks⟩:=
    marshalledDirectionsProgram_correct 1 false true weights (fun i j=>Y i j) (fun i j=>X j i)
      (virtualLeft n) (virtualRight n) (virtualWeights n) (logicalView B initial) hn rfl
      hInput hWeights hLeft hRight
  have h : ComputedSignDirections true weights (fun j i=>Y i j) (fun j i=>X j i) logicalFinal.memory k := by
    simpa only [hMarshal] using hComputed
  have heSource : execute sourceProgram ticks (logicalView B initial)=some logicalFinal := he
  obtain ⟨physicalFinal,hePhysical,hRel,hPrefix⟩:=
    execute_compile source_fresh (initial_relation 110900 110901 B initial hp hBase) heSource
  refine ⟨k,ticks,logicalFinal,physicalFinal,hePhysical,halted_compile hRel hh,hRel,hPrefix,?_,?_,h,
    NLAIndividualDyadicSigns.dyadic_square_lt_four_count n k hn h.witness,h.normLeft,h.normRight,?_,
    marshalledDirections_instruction_bound_square true n n ticks hn le_rfl hTicks⟩
  · intro address hAddress
    exact (hRel.memory address).trans (hMemory address hAddress)
  · intro r hr hBaseCell hScratchCell
    exact (hRel.indices r hBaseCell hScratchCell).trans (hIndices r hr)
  · refine h.retained.trans (Finset.sum_le_sum (fun i _=>?_))
    by_cases hGood : exactStoredGood X Y logicalFinal.memory i
    · have hOverlap:=NLAIndividualDyadicSigns.computed_exact_projector_overlap hn X Y weights
        logicalFinal.memory k h i hGood
      simp only [exactStoredGood] at hGood
      simp [hGood,hOverlap]
    · simp only [exactStoredGood] at hGood
      simp only [ite_eq_right hGood]
      split_ifs <;> first | exact hWeights i | exact le_rfl


end NLAIndividualPhysicalSigns
end
