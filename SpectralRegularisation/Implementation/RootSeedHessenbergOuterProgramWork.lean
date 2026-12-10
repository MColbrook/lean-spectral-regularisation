module

public import SpectralRegularisation.Implementation.RootSeedHessenbergStepFixedWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergPair
open DeterministicSpectralRegularisation

def outerAfterBase : ℕ := 6+stepProgram.length

def outerHaltPc : ℕ := outerAfterBase+6

def outerBefore : Program := [
  .indexLiteral 48600 1 1,
  .indexLiteral 48601 2 2,
  .indexLiteral 19 0 3,
  .indexAdd 20 19 48600 4,
  .indexAdd 21 19 48601 5,
  .indexBranchLT 21 0 6 outerHaltPc]

def outerAfter : Program := [
  .indexAdd 21 21 48600 (outerAfterBase+1),
  .indexBranchLT 21 0 6 (outerAfterBase+2),
  .indexAdd 19 19 48600 (outerAfterBase+3),
  .indexAdd 20 19 48600 (outerAfterBase+4),
  .indexAdd 21 19 48601 (outerAfterBase+5),
  .indexBranchLT 21 0 6 outerHaltPc,
  .halt]

def outerProgram : Program := embedProgram outerBefore stepProgram outerAfter (.copy 0 0 outerAfterBase)

theorem outerProgram_header :
    outerProgram[0]?=some (.indexLiteral 48600 1 1) ∧
    outerProgram[1]?=some (.indexLiteral 48601 2 2) ∧
    outerProgram[2]?=some (.indexLiteral 19 0 3) ∧
    outerProgram[3]?=some (.indexAdd 20 19 48600 4) ∧
    outerProgram[4]?=some (.indexAdd 21 19 48601 5) ∧
    outerProgram[5]?=some (.indexBranchLT 21 0 6 outerHaltPc) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem outerProgram_after (j : ℕ) : outerProgram[outerAfterBase+j]?=outerAfter[j]? := by
  have hB : outerBefore.length=6:=rfl
  have hIndex : outerBefore.length ≤ outerAfterBase+j := by
    rw [hB];unfold outerAfterBase;omega
  simp only [outerProgram,embedProgram,List.append_assoc]
  rw [List.getElem?_append_right hIndex]
  have hM : (stepProgram.map (relocateInstruction outerBefore.length (.copy 0 0 outerAfterBase))).length ≤
      outerAfterBase+j-outerBefore.length := by
    rw [List.length_map,hB];unfold outerAfterBase;omega
  rw [List.getElem?_append_right hM]
  have hi : outerAfterBase+j-outerBefore.length-
      (stepProgram.map (relocateInstruction outerBefore.length (.copy 0 0 outerAfterBase))).length=j := by
    rw [List.length_map,hB];unfold outerAfterBase;omega
  exact congrArg (fun index => outerAfter[index]?) hi

theorem outerProgram_control :
    outerProgram[outerAfterBase]?=some (.indexAdd 21 21 48600 (outerAfterBase+1)) ∧
    outerProgram[outerAfterBase+1]?=some (.indexBranchLT 21 0 6 (outerAfterBase+2)) ∧
    outerProgram[outerAfterBase+2]?=some (.indexAdd 19 19 48600 (outerAfterBase+3)) ∧
    outerProgram[outerAfterBase+3]?=some (.indexAdd 20 19 48600 (outerAfterBase+4)) ∧
    outerProgram[outerAfterBase+4]?=some (.indexAdd 21 19 48601 (outerAfterBase+5)) ∧
    outerProgram[outerAfterBase+5]?=some (.indexBranchLT 21 0 6 outerHaltPc) ∧
    outerProgram[outerHaltPc]?=some .halt := by
  exact ⟨by simpa [outerAfter] using outerProgram_after 0,
    by simpa [outerAfter] using outerProgram_after 1,
    by simpa [outerAfter] using outerProgram_after 2,
    by simpa [outerAfter] using outerProgram_after 3,
    by simpa [outerAfter] using outerProgram_after 4,
    by simpa [outerAfter] using outerProgram_after 5,
    by simpa [outerAfter,outerHaltPc] using outerProgram_after 6⟩

end NLARootSeedHessenbergPair
end
