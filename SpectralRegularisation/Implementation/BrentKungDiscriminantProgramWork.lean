module

public import SpectralRegularisation.Implementation.BrentKungPencilReductionResultWork
public import SpectralRegularisation.Implementation.BrentKungResultantUniformWork

@[expose] public section
noncomputable section
namespace NLABrentKungDiscriminantProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAExternalUniformMatrixBackend

/-- Ordinary original inputs34000=n,34001=p source,34002=q source,34003=arena. -/
def reductionAssignments : List Assignment := [
 .literal 7 0,.add 33000 34000 7,.add 33001 34001 7,.add 33002 34002 7,.add 33003 34003 7]

def zeroAssignments : List Assignment := [.literal 7 0,.literal 29300 1,.add 16 33108 7]

def criticalResultantAssignments : List Assignment := [
 .literal 7 0,.add 30000 33106 7,.add 30001 33104 7,.add 30002 33102 7,
 .add 30003 33107 7,.add 30004 33105 7,.add 30005 33103 7,.add 30006 33108 7]

def stationaryResultantAssignments : List Assignment := [
 .literal 7 0,.add 34510 0 7,.add 34511 16 7,.add 34512 17 7,
 .add 30000 33100 7,.add 30001 33104 7,.add 30002 33102 7,
 .add 30003 33101 7,.add 30004 33105 7,.add 30005 33103 7,.add 30006 34512 7]

/-- All product addresses are charged computations after the two actual
resultant calls. The same positive padding count suffices for both products. -/
def productLayoutAssignments (power : ℕ) : List Assignment := [
 .literal 34527 0,.literal 34528 1,.literal 34529 2,.literal 34530 4,.literal 34531 (67*(2^power)),
 .add 34513 0 34527,.add 34514 16 34527,.add 34515 17 34527,
 .mul 34516 34529 34513,.add 34516 34510 34516,.add 34516 34516 34528,
 .mul 34517 34529 34516,.mul 34518 34530 34516,.mul 34519 34531 34516,
 .add 34520 34515 34527,.add 34521 34520 34517,.add 34522 34520 34518,
 .add 34523 34522 34518,.add 34523 34523 34519,
 .add 34524 34523 34527,.add 34525 34524 34517,
 .add 34526 34525 34518,.add 34526 34526 34519,
 .add 0 34516 34527,.add 1 34513 34527,.add 16 34514 34527,.add 17 34520 34527]

def squareAssignments : List Assignment := [
 .add 0 34516 34527,.add 15 34520 34527,.add 16 34520 34527,
 .add 17 34522 34527,.add 18 34522 34518]

def firstPadAssignments : List Assignment := [
 .add 0 34516 34527,.add 1 34510 34527,.add 16 34511 34527,.add 17 34521 34527]

def squarePadAssignments : List Assignment := [
 .add 0 34516 34527,.add 1 34516 34527,.add 16 34522 34527,.add 17 34524 34527]

def productAssignments : List Assignment := [
 .add 0 34516 34527,.add 15 34521 34527,.add 16 34524 34527,
 .add 17 34525 34527,.add 18 34525 34518]

def returnAssignments : List Assignment := [
 .sub 0 34517 34528,.add 16 34525 34527,.add 17 34526 34527]

def blockLengths (backend : UniformBackend) (power : ℕ) : List ℕ := [
 (program reductionAssignments).length,(NLABrentKungPencilReductionProgram.reductionProgram power).length,1,
 (program zeroAssignments).length,NLABrentKungScalarOutput.scalarProgram.length,
 (program criticalResultantAssignments).length,(NLABrentKungGeneralProgram.generalProgram backend power).length,
 (program stationaryResultantAssignments).length,(NLABrentKungGeneralProgram.generalProgram backend power).length,
 (program (productLayoutAssignments power)).length,NLAPolynomialPadCopy.padCopyProgram.length,
 (program squareAssignments).length,(NLAToomRootProgram.rootProgram (2^power)).length,
 (program firstPadAssignments).length,NLAPolynomialPadCopy.padCopyProgram.length,
 (program squarePadAssignments).length,NLAPolynomialPadCopy.padCopyProgram.length,
 (program productAssignments).length,(NLAToomRootProgram.rootProgram (2^power)).length,
 (program returnAssignments).length,1]

def address (backend : UniformBackend) (power : ℕ) (b : ℕ) : ℕ := ((blockLengths backend power).take b).sum

def call (backend : UniformBackend) (power : ℕ) (b next : ℕ) (kernel : Program) : Program :=
 kernel.map (relocateInstruction (address backend power b) (.copy 0 0 (address backend power next)))

def dispatchProgram (backend : UniformBackend) (power : ℕ) : Program := [
 .indexBranchLT 33109 34000 (address backend power 5) (address backend power 3)]

def block (backend : UniformBackend) (power : ℕ) : ℕ → Program
 | 0 => call backend power 0 1 (program reductionAssignments)
 | 1 => call backend power 1 2 (NLABrentKungPencilReductionProgram.reductionProgram power)
 | 2 => dispatchProgram backend power
 | 3 => call backend power 3 4 (program zeroAssignments)
 | 4 => call backend power 4 20 NLABrentKungScalarOutput.scalarProgram
 | 5 => call backend power 5 6 (program criticalResultantAssignments)
 | 6 => call backend power 6 7 (NLABrentKungGeneralProgram.generalProgram backend power)
 | 7 => call backend power 7 8 (program stationaryResultantAssignments)
 | 8 => call backend power 8 9 (NLABrentKungGeneralProgram.generalProgram backend power)
 | 9 => call backend power 9 10 (program (productLayoutAssignments power))
 | 10 => call backend power 10 11 NLAPolynomialPadCopy.padCopyProgram
 | 11 => call backend power 11 12 (program squareAssignments)
 | 12 => call backend power 12 13 (NLAToomRootProgram.rootProgram (2^power))
 | 13 => call backend power 13 14 (program firstPadAssignments)
 | 14 => call backend power 14 15 NLAPolynomialPadCopy.padCopyProgram
 | 15 => call backend power 15 16 (program squarePadAssignments)
 | 16 => call backend power 16 17 NLAPolynomialPadCopy.padCopyProgram
 | 17 => call backend power 17 18 (program productAssignments)
 | 18 => call backend power 18 19 (NLAToomRootProgram.rootProgram (2^power))
 | 19 => call backend power 19 20 (program returnAssignments)
 | _ => [.halt]

def discriminantProgram (backend : UniformBackend) (power : ℕ) : Program := (List.range 21).flatMap (block backend power)
def beforeBlocks (backend : UniformBackend) (power : ℕ) (b : ℕ) : Program := ((List.range 21).take b).flatMap (block backend power)
def afterBlocks (backend : UniformBackend) (power : ℕ) (b : ℕ) : Program := ((List.range 21).drop (b+1)).flatMap (block backend power)
def callResult (backend : UniformBackend) (power : ℕ) (b next : ℕ) (s : MachineState) : MachineState :=
 NLAToomDFSController.jumpState (relocateState (address backend power b) s) (address backend power next)
def prepared (backend : UniformBackend) (power : ℕ) (b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
 callResult backend power b next (run args {s with pc:=0})

attribute [local irreducible] NLABrentKungGeneralProgram.generalProgram
  NLABrentKungPencilReductionProgram.reductionProgram NLAToomRootProgram.rootProgram
  NLAPolynomialPadCopy.padCopyProgram NLABrentKungScalarOutput.scalarProgram NLANaturalIndexCode.program

theorem block_length (backend : UniformBackend) (power : ℕ) (b : ℕ) (hb : b<21) :
 (block backend power b).length=(blockLengths backend power).getD b 0 := by
 interval_cases b <;> first | exact List.length_map _ | rfl

theorem root_split (backend : UniformBackend) (power : ℕ) (b : ℕ) (hb : b<21) :
 discriminantProgram backend power=beforeBlocks backend power b++block backend power b++afterBlocks backend power b := by
 interval_cases b <;> simp [discriminantProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem blockLengths_eq_map (backend : UniformBackend) (power : ℕ) :
 (List.range 21).map (fun b=>(block backend power b).length)=blockLengths backend power := by
 change [(block backend power 0).length,
   (block backend power 1).length,
   (block backend power 2).length,
   (block backend power 3).length,
   (block backend power 4).length,
   (block backend power 5).length,
   (block backend power 6).length,
   (block backend power 7).length,
   (block backend power 8).length,
   (block backend power 9).length,
   (block backend power 10).length,
   (block backend power 11).length,
   (block backend power 12).length,
   (block backend power 13).length,
   (block backend power 14).length,
   (block backend power 15).length,
   (block backend power 16).length,
   (block backend power 17).length,
   (block backend power 18).length,
   (block backend power 19).length,
   (block backend power 20).length]=blockLengths backend power
 rw [block_length backend power 0 (by decide),
   block_length backend power 1 (by decide),
   block_length backend power 2 (by decide),
   block_length backend power 3 (by decide),
   block_length backend power 4 (by decide),
   block_length backend power 5 (by decide),
   block_length backend power 6 (by decide),
   block_length backend power 7 (by decide),
   block_length backend power 8 (by decide),
   block_length backend power 9 (by decide),
   block_length backend power 10 (by decide),
   block_length backend power 11 (by decide),
   block_length backend power 12 (by decide),
   block_length backend power 13 (by decide),
   block_length backend power 14 (by decide),
   block_length backend power 15 (by decide),
   block_length backend power 16 (by decide),
   block_length backend power 17 (by decide),
   block_length backend power 18 (by decide),
   block_length backend power 19 (by decide),
   block_length backend power 20 (by decide)]
 rfl

theorem beforeBlocks_length (backend : UniformBackend) (power : ℕ) (b : ℕ) (hb : b<21) :
 (beforeBlocks backend power b).length=address backend power b := by
 unfold beforeBlocks address
 rw [List.length_flatMap,List.map_take,blockLengths_eq_map]

theorem root_at_call (backend : UniformBackend) (power : ℕ) (b next : ℕ) (kernel : Program) (hb : b<21)
 (hBlock : block backend power b=call backend power b next kernel) :
 discriminantProgram backend power=embedProgram (beforeBlocks backend power b) kernel (afterBlocks backend power b)
   (.copy 0 0 (address backend power next)) := by
 rw [root_split backend power b hb,hBlock]
 simp only [call,embedProgram,beforeBlocks_length backend power b hb]

theorem execute_call (backend : UniformBackend) (power : ℕ) (b next : ℕ) (kernel : Program) (hb : b<21)
 (hBlock : block backend power b=call backend power b next kernel) (initial result : MachineState)
 (hpc : initial.pc=address backend power b) (ticks : ℕ)
 (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
 execute (discriminantProgram backend power) (ticks+1) initial=some (callResult backend power b next result) := by
 have hStart : relocateState (beforeBlocks backend power b).length {initial with pc:=0}=initial := by
   rw [beforeBlocks_length backend power b hb]
   change {initial with pc:=address backend power b+0}=initial
   rw [Nat.add_zero,←hpc]
 have hTrace:=embedProgram_execute (beforeBlocks backend power b) kernel (afterBlocks backend power b)
   (.copy 0 0 (address backend power next)) ticks {initial with pc:=0} result he
 rw [←root_at_call backend power b next kernel hb hBlock,hStart] at hTrace
 have hFetch:=embedProgram_halt_target (beforeBlocks backend power b) kernel (afterBlocks backend power b)
   (.copy 0 0 (address backend power next)) result hh
 rw [←root_at_call backend power b next kernel hb hBlock] at hFetch
 rw [execute_add,hTrace,Option.bind_some]
 simpa only [callResult,beforeBlocks_length backend power b hb] using
   NLAToomDFSController.copy_self_execute (discriminantProgram backend power)
     (relocateState (beforeBlocks backend power b).length result) (address backend power next) hFetch

theorem root_halted (backend : UniformBackend) (power : ℕ) (s : MachineState) (hpc : s.pc=address backend power 20) :
 Halted (discriminantProgram backend power) s := by
 change (discriminantProgram backend power)[s.pc]?=some .halt
 rw [hpc,root_split backend power 20 (by decide),←beforeBlocks_length backend power 20 (by decide)]
 simpa only [block,List.append_assoc,List.singleton_append] using
   instruction_at_prefix (beforeBlocks backend power 20) (afterBlocks backend power 20) .halt

end NLABrentKungDiscriminantProgram
