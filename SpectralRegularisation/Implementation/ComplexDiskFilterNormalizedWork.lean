module

public import SpectralRegularisation.Implementation.ComplexDiskFilterNormalizeWork

@[expose] public section

/-! A fixed30-entry stable disk filter followed by the charged count/base
normalization. The final ordinary input count and source are the kept list,
and the original source becomes scratch. The frozen25-entry filter is reused
unchanged; both embeddings and all five metadata instructions are charged. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexDiskFilterNormalized
open DeterministicSpectralRegularisation NLAComplexDiskFilterProgram
  NLAComplexDiskFilterExecution NLAComplexDiskFilterMemory
  NLAComplexDiskFilterNormalize NLAComplexDiskFilterLink

def normalizationTail : Program := [
  .indexAdd 3 15 2 26,.indexAdd 0 1 2 27,
  .indexAdd 15 16 2 28,.indexAdd 16 3 2 29,.halt]

def normalizedProgram : Program :=
  embedProgram [] filterProgram normalizationTail (.indexLiteral 2 0 25)

theorem normalizedProgram_length : normalizedProgram.length=30 := rfl

theorem normalization_embed : normalizedProgram=
    embedProgram (filterProgram.take 24) normalizeProgram [] .halt := by rfl

theorem filter_halted_pc (s : MachineState) (hh : Halted filterProgram s) : s.pc=24 := by
  by_cases h : s.pc<25
  · interval_cases hp : s.pc <;> simp_all [Halted,filterProgram]
  · have hn : filterProgram[s.pc]?=none := by
      apply List.getElem?_eq_none
      simpa only [filterProgram_length] using not_lt.mp h
    simp [Halted,hn] at hh

theorem normalizedProgram_correct (s : MachineState) (hpc : s.pc=0)
    (hSep : Disjoint (Set.Ico (s.indices 15) (s.indices 15+2*s.indices 0))
      (Set.Ico (s.indices 16) (s.indices 16+2*s.indices 0))) :
    ∃ q u,execute normalizedProgram q s=some u ∧ Halted normalizedProgram u ∧
      q≤17*s.indices 0+13 ∧ u.indices 0=(outputValues s).length ∧
      u.indices 1=(outputValues s).length ∧
      u.indices 15=s.indices 16 ∧ u.indices 16=s.indices 15 ∧
      Words u.memory (u.indices 15) (outputValues s) ∧
      Disjoint (Set.Ico (u.indices 15) (u.indices 15+2*u.indices 0))
        (Set.Ico (u.indices 16) (u.indices 16+2*u.indices 0)) ∧
      (∀ a,a∉Set.Ico (s.indices 16) (s.indices 16+2*(outputValues s).length) → u.memory a=s.memory a) ∧
      (∀ a∈Set.Ico (s.indices 15) (s.indices 15+2*s.indices 0),u.memory a=s.memory a) ∧
      (∀ r,20≤r → u.indices r=s.indices r) ∧
      (∀ r,8≤r → u.registers r=s.registers r) := by
  obtain ⟨q,v,he,hh,hq,hK,hWords,hOut,hInput,hN,hNat,hReal⟩:=filterProgram_correct s hpc hSep
  have hFirst : execute normalizedProgram q s=some v := by
    have ht:=embedProgram_execute [] filterProgram normalizationTail (.indexLiteral 2 0 25) q s v he
    simpa [normalizedProgram,relocateState] using ht
  obtain ⟨u,hSecond,hStop,hU0,hU1,hU15,hU16,hMem,hRegs,hIndex⟩:=
    normalize_in_caller (filterProgram.take 24) [] .halt v (by
      simpa [filterProgram] using filter_halted_pc v hh)
  rw [←normalization_embed] at hSecond hStop
  have h0 : u.indices 0=(outputValues s).length:=hU0.trans hK
  have h15 : u.indices 15=s.indices 16:=hU15.trans (hNat 16 (by omega))
  have h16 : u.indices 16=s.indices 15:=hU16.trans (hNat 15 (by omega))
  refine ⟨q+5,u,NLAComplexArgmax.execute_trans normalizedProgram q 5 s v u hFirst hSecond,
    hStop,by omega,h0,hU1.trans hK,h15,h16,?_,?_,?_,?_,?_,?_⟩
  · rw [h15,hMem];exact hWords
  · rw [h15,h16,h0]
    exact smaller_swapped_separation _ _ _ _ (outputValues_length_le s) hSep
  · intro a ha;rw [hMem];exact hOut a ha
  · intro a ha;rw [hMem];exact hInput a ha
  · intro r hr;exact (hIndex r hr).trans (hNat r (by omega))
  · intro r hr;rw [hRegs];exact hReal r hr

theorem normalizedProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc=before.length)
    (hSep : Disjoint (Set.Ico (s.indices 15) (s.indices 15+2*s.indices 0))
      (Set.Ico (s.indices 16) (s.indices 16+2*s.indices 0))) :
    ∃ q u,execute (embedProgram before normalizedProgram after stop) q s=some u ∧
      (embedProgram before normalizedProgram after stop)[u.pc]?=some stop ∧
      q≤17*s.indices 0+13 ∧ u.indices 0=(outputValues s).length ∧
      u.indices 1=(outputValues s).length ∧
      u.indices 15=s.indices 16 ∧ u.indices 16=s.indices 15 ∧
      Words u.memory (u.indices 15) (outputValues s) ∧
      Disjoint (Set.Ico (u.indices 15) (u.indices 15+2*u.indices 0))
        (Set.Ico (u.indices 16) (u.indices 16+2*u.indices 0)) ∧
      (∀ a,a∉Set.Ico (s.indices 16) (s.indices 16+2*(outputValues s).length) → u.memory a=s.memory a) ∧
      (∀ a∈Set.Ico (s.indices 15) (s.indices 15+2*s.indices 0),u.memory a=s.memory a) ∧
      (∀ r,20≤r → u.indices r=s.indices r) ∧
      (∀ r,8≤r → u.registers r=s.registers r) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨q,u,he,hh,hq,h0,h1,h15,h16,hw,hs,ho,hi,hn,hr⟩:=normalizedProgram_correct initial rfl hSep
  have hStart : relocateState before.length initial=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have ht:=embedProgram_execute before normalizedProgram after stop q initial u he
  rw [hStart] at ht
  exact ⟨q,relocateState before.length u,ht,embedProgram_halt_target before normalizedProgram after stop u hh,
    hq,h0,h1,h15,h16,hw,hs,ho,hi,hn,hr⟩

theorem normalizedProgram_labelled_in_caller {α : Type*}
    (before after : Program) (stop : Instruction) (s : MachineState)
    (hpc : s.pc=before.length) (values : α→ℂ) (L : List α)
    (hInput : (List.range (s.indices 0)).map (inputValue s)=L.map values)
    (hSep : Disjoint (Set.Ico (s.indices 15) (s.indices 15+2*s.indices 0))
      (Set.Ico (s.indices 16) (s.indices 16+2*s.indices 0))) :
    let labels:=NLAMedianDiskFilter.filterDisk values ⟨s.registers 8,s.registers 9⟩ (s.registers 10) L
    ∃ q u,execute (embedProgram before normalizedProgram after stop) q s=some u ∧
      (embedProgram before normalizedProgram after stop)[u.pc]?=some stop ∧
      q≤17*s.indices 0+13 ∧ u.indices 0=labels.length ∧ u.indices 1=labels.length ∧
      u.indices 15=s.indices 16 ∧ u.indices 16=s.indices 15 ∧
      Words u.memory (u.indices 15) (labels.map values) ∧
      Disjoint (Set.Ico (u.indices 15) (u.indices 15+2*u.indices 0))
        (Set.Ico (u.indices 16) (u.indices 16+2*u.indices 0)) ∧
      (∀ a,a∉Set.Ico (s.indices 16) (s.indices 16+2*labels.length) → u.memory a=s.memory a) ∧
      (∀ a∈Set.Ico (s.indices 15) (s.indices 15+2*s.indices 0),u.memory a=s.memory a) ∧
      (∀ r,20≤r → u.indices r=s.indices r) ∧ (∀ r,8≤r → u.registers r=s.registers r) := by
  have hm:=outputValues_eq_model s values L hInput
  obtain ⟨q,u,he,hs,hq,h0,h1,h15,h16,hw,hSepF,ho,hi,hn,hr⟩:=normalizedProgram_in_caller before after stop s hpc hSep
  rw [hm,List.length_map] at h0 h1 ho
  rw [hm] at hw
  exact ⟨q,u,he,hs,hq,h0,h1,h15,h16,hw,hSepF,ho,hi,hn,hr⟩

end NLAComplexDiskFilterNormalized
end
