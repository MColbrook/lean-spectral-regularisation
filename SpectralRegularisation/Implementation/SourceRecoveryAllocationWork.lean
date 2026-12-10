module

public import SpectralRegularisation.Implementation.SourceRecoveryLayoutWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceRecoveryAllocation
open DeterministicSpectralRegularisation NLANaturalIndexCode NLASourceRecoveryLayout

theorem allocation_values (n w y u v anchor : ℕ) (s : MachineState)
    (h : NLASourceGramAllocation.Caches n w y u v anchor s) :
    Caches n w y u v anchor (run allocationArguments s) := by
  let t := run allocationArguments s
  have he (a : Assignment) (ha : a∈allocationArguments) :
      t.indices (destination a)=value a t.indices :=
    NLANaturalIndexSSA.run_equations allocationArguments allocation_safe s a ha
  have hOld : NLASourceGramAllocation.Caches n w y u v anchor t :=
    old_cache_transfer _ _ _ _ _ _ h (by
      intro i hi hHigh
      apply run_index_outside
      simp [allocationArguments,destination]
      omega)
  have h9201 : t.indices 9201=t.indices 8014+t.indices 8014 := he (.add 9201 8014 8014) (by simp [allocationArguments])
  have h9230 : t.indices 9230=t.indices 8026+t.indices 8013 := he (.add 9230 8026 8013) (by simp [allocationArguments])
  have h9231 : t.indices 9231=t.indices 8023+t.indices 9201 := he (.add 9231 8023 9201) (by simp [allocationArguments])
  have h9232 : t.indices 9232=t.indices 8024+t.indices 9201 := he (.add 9232 8024 9201) (by simp [allocationArguments])
  have h9233 : t.indices 9233=t.indices 8017+t.indices 8012 := he (.add 9233 8017 8012) (by simp [allocationArguments])
  have h9234 : t.indices 9234=t.indices 8005+t.indices 8013 := he (.add 9234 8005 8013) (by simp [allocationArguments])
  have h9235 : t.indices 9235=t.indices 9230+t.indices 9231 := he (.add 9235 9230 9231) (by simp [allocationArguments])
  have h9236 : t.indices 9236=t.indices 9235+t.indices 9232 := he (.add 9236 9235 9232) (by simp [allocationArguments])
  have h9237 : t.indices 9237=t.indices 9236+t.indices 9233 := he (.add 9237 9236 9233) (by simp [allocationArguments])
  have h9200 : t.indices 9200=t.indices 9237+t.indices 9234 := he (.add 9200 9237 9234) (by simp [allocationArguments])
  have h9202 : t.indices 9202=t.indices 9200+t.indices 8010 := he (.add 9202 9200 8010) (by simp [allocationArguments])
  have h9203 : t.indices 9203=t.indices 9202+t.indices 9201 := he (.add 9203 9202 9201) (by simp [allocationArguments])
  have h9204 : t.indices 9204=t.indices 9203+t.indices 9201 := he (.add 9204 9203 9201) (by simp [allocationArguments])
  have h9205 : t.indices 9205=t.indices 9204+t.indices 9201 := he (.add 9205 9204 9201) (by simp [allocationArguments])
  have h9206 : t.indices 9206=t.indices 9205+t.indices 8014 := he (.add 9206 9205 8014) (by simp [allocationArguments])
  have h9207 : t.indices 9207=t.indices 9206+t.indices 8014 := he (.add 9207 9206 8014) (by simp [allocationArguments])
  have h9208 : t.indices 9208=t.indices 9207+t.indices 8014 := he (.add 9208 9207 8014) (by simp [allocationArguments])
  have h9209 : t.indices 9209=t.indices 9208+t.indices 9201 := he (.add 9209 9208 9201) (by simp [allocationArguments])
  have h9210 : t.indices 9210=t.indices 9209+t.indices 9201 := he (.add 9210 9209 9201) (by simp [allocationArguments])
  have hWide : t.indices 9201=wideWords n w := by
    rw [h9201,hOld.thin_words]
    dsimp [wideWords]
    ring
  have hRaw : t.indices 9200=rawStop n w y u v anchor := by
    simp only [h9200,h9237,h9236,h9235,h9230,h9231,h9232,h9233,h9234,
      hOld.gram_eq,hOld.square_words,hOld.generator_left,hOld.generator_right,
      hOld.right_nodes,hOld.node_words,hOld.anchor_eq,hWide]
    dsimp [rawStop,NLAStructuredInverseArbitraryProgram.rawEnd,wideWords]
    ring
  have hLeft : t.indices 9202=leftProduct n w y u v anchor := by
    simpa only [h9202,hRaw,hOld.zero,Nat.add_zero,leftProduct]
  have hRight : t.indices 9203=rightProduct n w y u v anchor := by
    simpa only [h9203,hLeft,hWide,rightProduct]
  have hNeg : t.indices 9204=negativeLeft n w y u v anchor := by
    simpa only [h9204,hRight,hWide,negativeLeft]
  have hAdj : t.indices 9205=savedAdjointU n w y u v anchor := by
    simpa only [h9205,hNeg,hWide,savedAdjointU]
  have hV : t.indices 9206=negativeV n w y u v anchor := by
    simpa only [h9206,hAdj,hOld.thin_words,negativeV]
  have hZero : t.indices 9207=zeroTable n w y u v anchor := by
    simpa only [h9207,hV,hOld.thin_words,zeroTable]
  have hStack : t.indices 9208=paddedStack n w y u v anchor := by
    simpa only [h9208,hZero,hOld.thin_words,paddedStack]
  have hPL : t.indices 9209=paddedLeft n w y u v anchor := by
    simpa only [h9209,hStack,hWide,paddedLeft]
  have hPR : t.indices 9210=paddedRight n w y u v anchor := by
    simpa only [h9210,hPL,hWide,paddedRight]
  exact ⟨hOld,hWide,hRaw,hLeft,hRight,hNeg,hAdj,hV,hZero,hStack,hPL,hPR⟩

theorem allocation_execute (n w y u v anchor : ℕ) (s : MachineState) (hp : s.pc=0)
    (h : NLASourceGramAllocation.Caches n w y u v anchor s) :
    execute (program allocationArguments) 19 s=some (run allocationArguments s) ∧
      Halted (program allocationArguments) (run allocationArguments s) ∧
      Caches n w y u v anchor (run allocationArguments s) ∧
      (run allocationArguments s).memory=s.memory ∧ (run allocationArguments s).registers=s.registers ∧
      (∀ i, 9300 ≤ i → (run allocationArguments s).indices i=s.indices i) := by
  obtain ⟨he,hh,_⟩ := program_correct allocationArguments s hp
  refine ⟨he,hh,allocation_values _ _ _ _ _ _ s h,run_memory _ _,run_reals _ _,?_⟩
  intro i hi
  apply run_index_outside
  simp [allocationArguments,destination]
  omega

end NLASourceRecoveryAllocation
