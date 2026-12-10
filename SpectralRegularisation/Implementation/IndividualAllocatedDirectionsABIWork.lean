module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsProgramWork

@[expose] public section

/-! Exact ordinary Nat ABI preparation for all reused physical kernels.
The source/output arguments name stable high registers, not supplied values. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsABI
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAIndividualAllocatedDirectionsProgram

theorem copy_values (s : MachineState) (sourceSlot outputSlot countSlot : ℕ)
    (hs : 110000 ≤ sourceSlot) (ho : 110000 ≤ outputSlot) (hz : s.indices 110910=0) :
    (run (copySetup sourceSlot outputSlot countSlot) s).indices 0=s.indices countSlot ∧
      (run (copySetup sourceSlot outputSlot countSlot) s).indices 15=s.indices sourceSlot ∧
      (run (copySetup sourceSlot outputSlot countSlot) s).indices 16=s.indices outputSlot := by
  simp [copySetup,run,applyAssignment,destination,value,hz,
    show sourceSlot≠0 by omega,show outputSlot≠0 by omega,show outputSlot≠15 by omega]

theorem transpose_values (s : MachineState) (sourceSlot outputSlot : ℕ)
    (hs : 110000 ≤ sourceSlot) (ho : 110000 ≤ outputSlot) (hz : s.indices 110910=0) :
    (run (transposeSetup sourceSlot outputSlot) s).indices 3200=s.indices 110000 ∧
      (run (transposeSetup sourceSlot outputSlot) s).indices 3201=s.indices 110000 ∧
      (run (transposeSetup sourceSlot outputSlot) s).indices 3202=s.indices sourceSlot ∧
      (run (transposeSetup sourceSlot outputSlot) s).indices 3203=s.indices outputSlot := by
  simp [transposeSetup,run,applyAssignment,destination,value,hz,
    show sourceSlot≠3200 by omega,show sourceSlot≠3201 by omega,
    show outputSlot≠3200 by omega,show outputSlot≠3201 by omega,show outputSlot≠3202 by omega]

theorem selector_values (s : MachineState) (hz : s.indices 110910=0) :
    (run selectorSetup s).indices 0=s.indices 110000 ∧
      (run selectorSetup s).indices 12=s.indices 110000 ∧
      (run selectorSetup s).indices 24=s.indices 110020 ∧
      (run selectorSetup s).indices 25=s.indices 110021 ∧
      (run selectorSetup s).indices 26=s.indices 110022 := by
  simp [selectorSetup,run,applyAssignment,destination,value,hz]

theorem pack_values (s : MachineState) (sourceSlot outputSlot : ℕ)
    (hs : sourceSlot < 110100) (ho : outputSlot < 110100) (hz : s.indices 110910=0) :
    (run (packSetup sourceSlot outputSlot) s).indices 110300=s.indices 110000 ∧
      (run (packSetup sourceSlot outputSlot) s).indices 110301=s.indices sourceSlot ∧
      (run (packSetup sourceSlot outputSlot) s).indices 110302=s.indices outputSlot := by
  simp [packSetup,run,applyAssignment,destination,value,hz,
    show sourceSlot≠110300 by omega,show outputSlot≠110300 by omega,show outputSlot≠110301 by omega]

theorem product_values (s : MachineState) (matrixSlot vectorSlot outputSlot : ℕ)
    (hm : 110000 ≤ matrixSlot) (hv : 110000 ≤ vectorSlot) (ho : 110000 ≤ outputSlot)
    (hz : s.indices 110910=0) :
    (run (productSetup matrixSlot vectorSlot outputSlot) s).indices 47000=s.indices 110000 ∧
      (run (productSetup matrixSlot vectorSlot outputSlot) s).indices 47001=1 ∧
      (run (productSetup matrixSlot vectorSlot outputSlot) s).indices 47002=s.indices matrixSlot ∧
      (run (productSetup matrixSlot vectorSlot outputSlot) s).indices 47003=s.indices vectorSlot ∧
      (run (productSetup matrixSlot vectorSlot outputSlot) s).indices 47004=s.indices outputSlot := by
  simp [productSetup,run,applyAssignment,destination,value,hz,
    show matrixSlot≠47000 by omega,show matrixSlot≠47001 by omega,
    show vectorSlot≠47000 by omega,show vectorSlot≠47001 by omega,show vectorSlot≠47002 by omega,
    show outputSlot≠47000 by omega,show outputSlot≠47001 by omega,
    show outputSlot≠47002 by omega,show outputSlot≠47003 by omega]

theorem map_values (s : MachineState) (sourceSlot : ℕ)
    (hs : sourceSlot < 110100) (hz : s.indices 110910=0) :
    (run (mapSetup sourceSlot) s).indices 110200=s.indices 110000 ∧
      (run (mapSetup sourceSlot) s).indices 110201=s.indices sourceSlot ∧
      (run (mapSetup sourceSlot) s).indices 110202=s.indices sourceSlot := by
  simp [mapSetup,run,applyAssignment,destination,value,hz,
    show sourceSlot≠110200 by omega,show sourceSlot≠110201 by omega]

end NLAIndividualAllocatedDirectionsABI
end
