module

public import SpectralRegularisation.Implementation.BatchedPolynomialWindowControlWork

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialWindowBranch
open DeterministicSpectralRegularisation
open NLABatchedPolynomialWindowProgram

theorem instruction_at (b : ℕ) (instruction : Instruction) (hb : b < 17)
    (hBlock : block b=[instruction]) : panelProgram[address b]?=some instruction := by
  rw [program_split b hb,←beforeBlocks_length b hb]
  simp [hBlock]

theorem branch_execute (b left right yes no : ℕ) (hb : b < 17)
    (hBlock : block b=[.indexBranchLT left right (address yes) (address no)])
    (s : MachineState) (hpc : s.pc=address b) :
    execute panelProgram 1 s=some
      {s with pc:=if s.indices left < s.indices right then address yes else address no} := by
  have hAt := instruction_at b _ hb hBlock
  simp [execute,step,hpc,hAt]

end NLABatchedPolynomialWindowBranch
