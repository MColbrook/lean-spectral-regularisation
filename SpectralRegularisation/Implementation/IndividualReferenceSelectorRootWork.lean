module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorProgramWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorPowerJoinWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorWeightRootWork

@[expose] public section

/-! Actual whole raw reference selector. All intermediate gap/score,
maximum, depth, power-table and weight invariants are constructed by
executing their fixed producers. This is the honest quadratic baseline. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorRoot
open DeterministicSpectralRegularisation NLAIndividualReferenceSelector
  NLAIndividualReferenceSelectorProgram NLAIndividualReferenceSelectorPowerMath

theorem program_correct (initial : MachineState) (hp : initial.pc=0)
    (hn : 2 ≤ initial.indices 0) (hb : NLAIndividualReferenceSelectorFrontData.SourcesBefore initial) :
    ∃ ticks final,execute selectorProgram ticks initial=some final ∧ Halted selectorProgram final ∧
      ticks ≤ 1000*((initial.indices 0+1)^2+(initial.indices 0+1)*(depth initial+1)) ∧
      NLAIndividualReferenceSelectorWeightRoot.Result initial final := by
  obtain ⟨f,frontFinal,heF,hhF,hpcF,hf,hFront⟩:=
    NLAIndividualReferenceSelectorFrontRoot.program_correct initial hp hn hb
  have hStart : {initial with pc:=0}=initial := by rw [←hp]
  have heF' : execute NLAIndividualReferenceSelectorFrontProgram.frontProgram f
      {initial with pc:=0}=some frontFinal := by simpa only [hStart] using heF
  let first:=callResult 1 frontFinal
  have heA : execute selectorProgram (f+1) initial=some first :=
    execute_call 0 1 NLAIndividualReferenceSelectorFrontProgram.frontProgram (by decide) rfl
      initial frontFinal (by simpa only [address_zero] using hp) f heF' hhF
  have hFront' : NLAIndividualReferenceSelectorFrontRoot.Result initial {first with pc:=0} :=
    ⟨NLAIndividualReferenceSelectorFrontData.cache_pc_transfer hFront.cache 0,hFront.frontier⟩
  obtain ⟨powerFinal,heP,hhP,hPower⟩:=
    NLAIndividualReferenceSelectorPowerLoop.program_correct {first with pc:=0} rfl
  have hD : depthFor ({first with pc:=0}.registers 14)=depth initial := by
    rw [hFront'.cache.maximum,NLAIndividualReferenceSelectorFrontData.maxBefore_final]
    rfl
  have heP' : execute NLAIndividualReferenceSelectorPowerState.powerProgram (5*depth initial+8)
      {first with pc:=0}=some powerFinal := by simpa only [hD] using heP
  let second:=callResult 2 powerFinal
  have heB : execute selectorProgram (5*depth initial+9) first=some second :=
    execute_call 1 2 NLAIndividualReferenceSelectorPowerState.powerProgram (by decide) rfl
      first powerFinal rfl (5*depth initial+8) heP' hhP
  have hStable:=NLAIndividualReferenceSelectorPowerJoin.stable_after_power hFront' hPower
  obtain ⟨w,weightFinal,heW,hhW,hpcW,hw,hWeight⟩:=
    NLAIndividualReferenceSelectorWeightRoot.program_correct initial {second with pc:=0} rfl hn
      (NLAIndividualReferenceSelectorWeightData.stable_pc_transfer hStable 0)
  let final:=callResult 3 weightFinal
  have heC : execute selectorProgram (w+1) second=some final :=
    execute_call 2 3 NLAIndividualReferenceSelectorWeightProgram.weightProgram (by decide) rfl
      second weightFinal rfl w heW hhW
  refine ⟨(f+1)+((5*depth initial+9)+(w+1)),final,?_,program_halted final rfl,?_,?_⟩
  · rw [execute_add,heA,Option.bind_some,execute_add,heB,Option.bind_some]
    exact heC
  · nlinarith only [hf,hw,Nat.zero_le (initial.indices 0*depth initial)]
  · exact ⟨NLAIndividualReferenceSelectorWeightData.cache_pc_transfer hWeight.cache (address 3),hWeight.decision⟩

end NLAIndividualReferenceSelectorRoot
end
