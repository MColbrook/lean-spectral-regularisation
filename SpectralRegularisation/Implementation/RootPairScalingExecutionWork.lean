module

public import SpectralRegularisation.Implementation.RootPairScalingTailFieldsWork

@[expose] public section

/-! Fixed ordinary scaling, including the zero branch with no division. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPairScaling
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def scalingProgram : Program := sequenceProgram prefixProgram tailProgram

structure Values (initial final : MachineState) : Prop where
  scale : final.registers 4=max (max |initial.registers 0| |initial.registers 1|)
    (max |initial.registers 2| |initial.registers 3|)
  scaled0 : final.registers 5=initial.registers 0/final.registers 4
  scaled1 : final.registers 6=initial.registers 1/final.registers 4
  scaled2 : final.registers 7=initial.registers 2/final.registers 4
  scaled3 : final.registers 8=initial.registers 3/final.registers 4
  squareSum : final.registers 9=((final.registers 5)^2+(final.registers 6)^2)+
    ((final.registers 7)^2+(final.registers 8)^2)
  flag : final.registers 16=if final.registers 4=0 then 0 else 1
  original : ∀ j,j < 4 → final.registers j=initial.registers j
  memory : final.memory=initial.memory
  indices : final.indices=initial.indices
  high : ∀ j,20 ≤ j → final.registers j=initial.registers j

theorem Values.relocate {s f : MachineState} (h : Values s f) (offset : ℕ) :
    Values s (relocateState offset f) := by
  exact ⟨h.scale,h.scaled0,h.scaled1,h.scaled2,h.scaled3,h.squareSum,h.flag,
    h.original,h.memory,h.indices,h.high⟩

theorem zero_values (s : MachineState) (hc : (prefixState s).registers 4=0) :
    Values s (tailZeroState {prefixState s with pc:=0}) := by
  classical
  obtain ⟨hMax,hZero,hMem,hNat,hRegs⟩:=prefixState_fields s
  obtain ⟨hC,h5,h6,h7,h8,h9,hFlag⟩:=tailZeroState_fields {prefixState s with pc:=0}
  obtain ⟨_,_,_,_,hFrames⟩:=tail_states_frames {prefixState s with pc:=0}
  refine ⟨hC.trans hMax,?_,?_,?_,?_,?_,?_,?_,rfl,rfl,?_⟩
  · simp only [h5,hC,hc,div_zero]
  · simp only [h6,hC,hc,div_zero]
  · simp only [h7,hC,hc,div_zero]
  · simp only [h8,hC,hc,div_zero]
  · norm_num [h9,h5,h6,h7,h8]
  · simp only [hFlag,hC,hc,ite_true]
  · intro j hj
    exact ((hFrames j (Or.inl hj)).1).trans (hRegs j (Or.inl hj))
  · intro j hj
    exact ((hFrames j (Or.inr hj)).1).trans (hRegs j (Or.inr hj))

theorem positive_values (s : MachineState) (hc : (prefixState s).registers 4 ≠ 0) :
    Values s (tailPositiveState {prefixState s with pc:=0}) := by
  classical
  obtain ⟨hMax,hZero,hMem,hNat,hRegs⟩:=prefixState_fields s
  obtain ⟨hC,h5,h6,h7,h8,h9,hFlag⟩:=tailPositiveState_fields {prefixState s with pc:=0}
  obtain ⟨_,_,_,_,hFrames⟩:=tail_states_frames {prefixState s with pc:=0}
  have h0 := hRegs 0 (Or.inl (by decide))
  have h1 := hRegs 1 (Or.inl (by decide))
  have h2 := hRegs 2 (Or.inl (by decide))
  have h3 := hRegs 3 (Or.inl (by decide))
  refine ⟨hC.trans hMax,?_,?_,?_,?_,?_,?_,?_,rfl,rfl,?_⟩
  · simpa only [hC,h0] using h5
  · simpa only [hC,h1] using h6
  · simpa only [hC,h2] using h7
  · simpa only [hC,h3] using h8
  · simpa only [h5,h6,h7,h8] using h9
  · simp only [hFlag,hC,hc,ite_false]
  · intro j hj
    exact ((hFrames j (Or.inl hj)).2).trans (hRegs j (Or.inl hj))
  · intro j hj
    exact ((hFrames j (Or.inr hj)).2).trans (hRegs j (Or.inr hj))

theorem scalingProgram_correct (s : MachineState) (hpc : s.pc=0) :
    ∃ ticks final,execute scalingProgram ticks s=some final ∧
      Halted scalingProgram final ∧ ticks ≤ 38 ∧ Values s final := by
  classical
  obtain ⟨hRun,hHalt⟩:=prefixProgram_execute s hpc
  have hz : ({prefixState s with pc:=0}).registers 10=0 := (prefixState_fields s).2.1
  by_cases hc : (prefixState s).registers 4=0
  · obtain ⟨hr,hh⟩:=tailProgram_zero {prefixState s with pc:=0} rfl hz hc
    have he:=execute_sequence prefixProgram tailProgram s (prefixState s)
      (tailZeroState {prefixState s with pc:=0}) 24 7 hRun hHalt hr
    have ht:=halted_sequence prefixProgram tailProgram (tailZeroState {prefixState s with pc:=0}) hh
    exact ⟨32,relocateState prefixProgram.length (tailZeroState {prefixState s with pc:=0}),
      he,ht,by decide,(zero_values s hc).relocate prefixProgram.length⟩
  · obtain ⟨hr,hh⟩:=tailProgram_positive {prefixState s with pc:=0} rfl hz hc
    have he:=execute_sequence prefixProgram tailProgram s (prefixState s)
      (tailPositiveState {prefixState s with pc:=0}) 24 13 hRun hHalt hr
    have ht:=halted_sequence prefixProgram tailProgram (tailPositiveState {prefixState s with pc:=0}) hh
    exact ⟨38,relocateState prefixProgram.length (tailPositiveState {prefixState s with pc:=0}),
      he,ht,by decide,(positive_values s hc).relocate prefixProgram.length⟩

theorem scalingProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc=before.length) :
    ∃ ticks final,execute (embedProgram before scalingProgram after stop) ticks s=some final ∧
      (embedProgram before scalingProgram after stop)[final.pc]?=some stop ∧
      ticks ≤ 38 ∧ Values s final := by
  obtain ⟨t,u,hr,hh,ht,hv⟩:=scalingProgram_correct {s with pc:=0} rfl
  have he:=embedProgram_execute before scalingProgram after stop t {s with pc:=0} u hr
  have hEntry : relocateState before.length {s with pc:=0}=s := by
    cases s; simp_all [relocateState]
  rw [hEntry] at he
  refine ⟨t,relocateState before.length u,he,
    embedProgram_halt_target before scalingProgram after stop u hh,ht,?_⟩
  exact ⟨hv.scale,hv.scaled0,hv.scaled1,hv.scaled2,hv.scaled3,hv.squareSum,hv.flag,
    hv.original,hv.memory,hv.indices,hv.high⟩

end NLARootPairScaling
end
