module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGSBodyPreservationWork

@[expose] public section

/-! Complete actual r-column GS loop. Every body execution and invariant
step is constructed from the ordinary source and current computed arrays;
all zero-width and dependent/zero-column cases remain in the domain. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorGSLoop
open DeterministicSpectralRegularisation
open NLALocalIterationLowNumeratorGSData NLALocalIterationLowNumeratorGSState
open NLALocalIterationLowNumeratorCore NLALocalIterationLowNumeratorGSBodyProgram

theorem loopProgram_correct (original : MachineState) (initial : MachineState) (hp : initial.pc=0)
    (hOld : Invariant original 0 initial)
    (hSource : original.indices 15+2*(original.indices 0*original.indices 1) <= original.indices 31) :
    ∃ ticks final,execute loopProgram ticks initial=some final ∧ Halted loopProgram final ∧
      ticks <= original.indices 1*(clock (original.indices 0) (original.indices 1)+2)+1 ∧
      Invariant original (original.indices 1) final := by
  let Inv : ℕ → MachineState → Prop:=fun j s=>Invariant original j s
  have hBody : ∀ (j : ℕ) (u : MachineState),j < original.indices 1 → u.pc=0 → u.indices 119016=j →
      u.indices 119001=original.indices 1 → u.indices 119094=1 → Inv j u →
      ∃ ticks next,execute loopProgram ticks {u with pc:=1}=some next ∧
        ticks <= clock (original.indices 0) (original.indices 1) ∧
        loopProgram[next.pc]?=some (.indexAdd 119016 119016 119094 0) ∧
        next.indices 119016=j ∧ next.indices 119001=original.indices 1 ∧ next.indices 119094=1 ∧
        Inv (j+1) (countedLoopBump next 119016 119094 0) := by
    intro j u hj _ _ _ _ hInv
    obtain ⟨ticks,raw,he,hh,ht,hCore,hNext⟩:=NLALocalIterationLowNumeratorGSBodyPreservation.body_preserves
      original j {u with pc:=0} rfl (invariant_pc hInv 0) hj hSource
    let next:=relocateState 1 raw
    obtain ⟨heLoop,hFetch⟩:=NLALocalIterationMixedMomentLoopCode.kernel_execute 119016 119001 119094 bodyProgram
      {u with pc:=1} raw rfl ticks he hh
    have hCN : Core original j 0 next:=hCore.output_pc (1+raw.pc)
    exact ⟨ticks,next,heLoop,ht,hFetch,hCN.column,hCN.width,hCN.one,hNext⟩
  obtain ⟨ticks,final,he,hPC,_,_,_,hInv,ht⟩:=countedLoop_execution_at loopProgram 119016 119001 119094
    0 1 (bodyProgram.length+1) (original.indices 1) (clock (original.indices 0) (original.indices 1))
    (by decide) (by decide) (NLALocalIterationMixedMomentLoopCode.guard_at _ _ _ _) Inv hBody
    (original.indices 1) 0 initial (by omega) hp hOld.core.column hOld.core.width hOld.core.one hOld
  exact ⟨ticks,final,he,NLALocalIterationMixedMomentLoopCode.code_halted _ _ _ _ final hPC,ht,invariant_pc hInv final.pc⟩

end NLALocalIterationLowNumeratorGSLoop
end
