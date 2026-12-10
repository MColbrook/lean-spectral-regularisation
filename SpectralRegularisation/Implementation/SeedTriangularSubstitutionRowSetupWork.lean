module

public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionRowProgramWork

@[expose] public section

/-! Kernel-certified addresses and ABI for the actual substitution row.
Only ordinary natural-register input values occur in these equations. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionRowSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANaturalIndexSSA
  NLASeedTriangularSubstitutionRowProgram

def StableIndex (i : ℕ) : Prop := 101000 ≤ i ∧ i≠101005 ∧ (i < 101110 ∨ 101193 ≤ i)

theorem setup_safe : Safe setupAssignments := by decide

theorem inverse_safe : Safe inverseAssignments := by decide

theorem product_safe : Safe productAssignments := by decide

theorem setup_destinations :
    setupAssignments.all (fun a=>decide (destination a < 101000 ∨ destination a=101005 ∨
      (101110 ≤ destination a ∧ destination a < 101193)))=true := by decide

theorem setup_index_frame (s : MachineState) (i : ℕ) (hi : StableIndex i) :
    (run setupAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hb : destination a < 101000 ∨ destination a=101005 ∨
      (101110 ≤ destination a ∧ destination a < 101193) :=
    of_decide_eq_true ((List.all_eq_true.mp setup_destinations) a ha)
  rcases hi with ⟨hi,he,hreg⟩
  omega

theorem setup_values (s : MachineState) :
    (run setupAssignments s).indices 101005=s.indices 101004+2 ∧
    (run setupAssignments s).indices 101113=s.indices 101003+2*(s.indices 101101*s.indices 101000+s.indices 101100) ∧
    (run setupAssignments s).indices 101118=s.indices 101001+2*(s.indices 101101*s.indices 101000+s.indices 101101) ∧
    (run setupAssignments s).indices 101119=s.indices 101001+2*(s.indices 101101*s.indices 101000+s.indices 101101)+1 ∧
    (run setupAssignments s).indices 101120=s.indices 101002+2*s.indices 101100 ∧
    (run setupAssignments s).indices 101121=s.indices 101002+2*s.indices 101100+1 ∧
    (run setupAssignments s).indices 101122=s.indices 101004+3 ∧
    (run setupAssignments s).indices 101190=0 ∧
    (run setupAssignments s).indices 101191=1 ∧
    (run setupAssignments s).indices 101192=2 ∧
    (run setupAssignments s).indices 0=s.indices 101000 ∧
    (run setupAssignments s).indices 1=s.indices 101000 ∧
    (run setupAssignments s).indices 15=s.indices 101001+2*(s.indices 101101*s.indices 101000) ∧
    (run setupAssignments s).indices 16=s.indices 101003+2*s.indices 101100 ∧
    (run setupAssignments s).indices 17=s.indices 101004 := by
  let f:=(run setupAssignments s).indices
  have E (a : Assignment) (ha : a ∈ setupAssignments) : f (destination a)=value a f :=
    run_equations setupAssignments setup_safe s a ha
  have hz : f 101190=0 := E (.literal 101190 0) (by simp [setupAssignments])
  have hone : f 101191=1 := E (.literal 101191 1) (by simp [setupAssignments])
  have htwo : f 101192=2 := E (.literal 101192 2) (by simp [setupAssignments])
  have hn : f 101000=s.indices 101000 := setup_index_frame _ _ (by dsimp [StableIndex];decide)
  have hT : f 101001=s.indices 101001 := setup_index_frame _ _ (by dsimp [StableIndex];decide)
  have hNu : f 101002=s.indices 101002 := setup_index_frame _ _ (by dsimp [StableIndex];decide)
  have hS : f 101003=s.indices 101003 := setup_index_frame _ _ (by dsimp [StableIndex];decide)
  have hTemp : f 101004=s.indices 101004 := setup_index_frame _ _ (by dsimp [StableIndex];decide)
  have hCol : f 101100=s.indices 101100 := setup_index_frame _ _ (by dsimp [StableIndex];decide)
  have hRow : f 101101=s.indices 101101 := setup_index_frame _ _ (by dsimp [StableIndex];decide)
  have hRowN : f 101110=s.indices 101101*s.indices 101000 := by
    have he:=E (.mul 101110 101101 101000) (by simp [setupAssignments])
    simpa only [destination,value,hRow,hn] using he
  have hSlotIndex : f 101111=s.indices 101101*s.indices 101000+s.indices 101100 := by
    have he:=E (.add 101111 101110 101100) (by simp [setupAssignments])
    simpa only [destination,value,hRowN,hCol] using he
  have hSlotOffset : f 101112=2*(s.indices 101101*s.indices 101000+s.indices 101100) := by
    have he:=E (.mul 101112 101192 101111) (by simp [setupAssignments])
    simpa only [destination,value,htwo,hSlotIndex] using he
  have hSlot : f 101113=s.indices 101003+2*(s.indices 101101*s.indices 101000+s.indices 101100) := by
    have he:=E (.add 101113 101003 101112) (by simp [setupAssignments])
    simpa only [destination,value,hS,hSlotOffset] using he
  have hRowOffset : f 101114=2*(s.indices 101101*s.indices 101000) := by
    have he:=E (.mul 101114 101192 101110) (by simp [setupAssignments])
    simpa only [destination,value,htwo,hRowN] using he
  have hColOffset : f 101115=2*s.indices 101100 := by
    have he:=E (.mul 101115 101192 101100) (by simp [setupAssignments])
    simpa only [destination,value,htwo,hCol] using he
  have hDiagIndex : f 101116=s.indices 101101*s.indices 101000+s.indices 101101 := by
    have he:=E (.add 101116 101110 101101) (by simp [setupAssignments])
    simpa only [destination,value,hRowN,hRow] using he
  have hDiagOffset : f 101117=2*(s.indices 101101*s.indices 101000+s.indices 101101) := by
    have he:=E (.mul 101117 101192 101116) (by simp [setupAssignments])
    simpa only [destination,value,htwo,hDiagIndex] using he
  have hDiag : f 101118=s.indices 101001+2*(s.indices 101101*s.indices 101000+s.indices 101101) := by
    have he:=E (.add 101118 101001 101117) (by simp [setupAssignments])
    simpa only [destination,value,hT,hDiagOffset] using he
  have hDiagIm : f 101119=s.indices 101001+2*(s.indices 101101*s.indices 101000+s.indices 101101)+1 := by
    have he:=E (.add 101119 101118 101191) (by simp [setupAssignments])
    simpa only [destination,value,hDiag,hone] using he
  have hValue : f 101120=s.indices 101002+2*s.indices 101100 := by
    have he:=E (.add 101120 101002 101115) (by simp [setupAssignments])
    simpa only [destination,value,hNu,hColOffset] using he
  have hValueIm : f 101121=s.indices 101002+2*s.indices 101100+1 := by
    have he:=E (.add 101121 101120 101191) (by simp [setupAssignments])
    simpa only [destination,value,hValue,hone] using he
  have hInverse : f 101005=s.indices 101004+2 := by
    have he:=E (.add 101005 101004 101192) (by simp [setupAssignments])
    simpa only [destination,value,hTemp,htwo] using he
  have hInverseIm : f 101122=s.indices 101004+3 := by
    have he:=E (.add 101122 101005 101191) (by simp [setupAssignments])
    simp only [destination,value,hInverse,hone] at he
    omega
  have hN0 : f 0=s.indices 101000 := by
    have he:=E (.add 0 101000 101190) (by simp [setupAssignments])
    simpa only [destination,value,hn,hz,Nat.add_zero] using he
  have hStride : f 1=s.indices 101000 := by
    have he:=E (.add 1 101000 101190) (by simp [setupAssignments])
    simpa only [destination,value,hn,hz,Nat.add_zero] using he
  have hLeft : f 15=s.indices 101001+2*(s.indices 101101*s.indices 101000) := by
    have he:=E (.add 15 101001 101114) (by simp [setupAssignments])
    simpa only [destination,value,hT,hRowOffset] using he
  have hRight : f 16=s.indices 101003+2*s.indices 101100 := by
    have he:=E (.add 16 101003 101115) (by simp [setupAssignments])
    simpa only [destination,value,hS,hColOffset] using he
  have hOutput : f 17=s.indices 101004 := by
    have he:=E (.add 17 101004 101190) (by simp [setupAssignments])
    simpa only [destination,value,hTemp,hz,Nat.add_zero] using he
  exact ⟨hInverse,hSlot,hDiag,hDiagIm,hValue,hValueIm,hInverseIm,hz,hone,htwo,hN0,hStride,hLeft,hRight,hOutput⟩

end NLASeedTriangularSubstitutionRowSetup
end
