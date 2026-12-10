module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdFastBoundaryWork
public import SpectralRegularisation.Implementation.PolynomialPadCopyWork
public import SpectralRegularisation.Implementation.PolynomialHalfGcdNodeStartWork

@[expose] public section

/-! Fixed ordinary-input HGCD frontend. Runtime metadata2000..2004 contains
raw f/g counts, their absolute bases and a fresh allocation base. The code
copies raw words, discovers both degrees, computes the relative frontier,
stack room and encoder bound, then invokes the actual fixed HGCD program.
The intervening address gap is not cleared; all actual copied words are
charged by the copy kernels. Correctness/total cost are separate below. -/

noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialHalfGcdRawFrontProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

attribute [local irreducible] NLAPolynomialHalfGcdProgram.rootProgram

def initialAssignments : List Assignment := [
  .literal 2005 0,.literal 2006 1,.literal 2007 2,
  .add 2008 2000 2001,.mul 2009 2000 2007,.mul 2010 2008 2007,
  .add 2011 2004 2009,
  .add 0 2000 2005,.add 1 2000 2005,.add 16 2002 2005,.add 17 2004 2005]

def secondCopyAssignments : List Assignment := [
  .add 0 2001 2005,.add 1 2001 2005,.add 16 2003 2005,.add 17 2011 2005]

def nodeAssignments : List Assignment := [
  .add 1500 2000 2005,.add 1501 2001 2005,.literal 1502 0,.add 1503 2009 2005,
  .add 1600 2004 2005,.add 1601 2010 2005,.literal 1590 0]

def allocationAssignments (radix : ℕ) : List Assignment := [
  .literal 2012 (10000*(radix+1)),.mul 2013 1500 1500,.mul 2014 2012 2013,
  .add 2015 2010 2014,.add 1605 2004 2015,
  .add 2016 1500 2005,.add 2017 1501 2005,
  .literal 2018 39,.mul 2019 2018 1500,.add 2020 1605 2019,.literal 1590 0]

def finishAssignments : List Assignment := [
  .add 0 1609 2005,.add 15 1600 1608,.add 16 1620 2005,
  .add 17 2020 2005,.add 18 2016 2005,.add 19 2017 2005]

def blockLengths (radix : ℕ) : List ℕ := [
  (program initialAssignments).length,NLAPolynomialPadCopy.padCopyProgram.length,
  (program secondCopyAssignments).length,NLAPolynomialPadCopy.padCopyProgram.length,
  (program nodeAssignments).length,NLAPolynomialHalfGcdNodeStart.startProgram.length,
  (program (allocationAssignments radix)).length,NLAPolynomialHalfGcdProgram.rootProgram radix |>.length,
  (program finishAssignments).length,1]

def address (radix b : ℕ) : ℕ := ((blockLengths radix).take b).sum

def call (radix b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address radix b) (.copy 0 0 (address radix next)))

def block (radix : ℕ) : ℕ → Program
  | 0 => call radix 0 1 (program initialAssignments)
  | 1 => call radix 1 2 NLAPolynomialPadCopy.padCopyProgram
  | 2 => call radix 2 3 (program secondCopyAssignments)
  | 3 => call radix 3 4 NLAPolynomialPadCopy.padCopyProgram
  | 4 => call radix 4 5 (program nodeAssignments)
  | 5 => call radix 5 6 NLAPolynomialHalfGcdNodeStart.startProgram
  | 6 => call radix 6 7 (program (allocationAssignments radix))
  | 7 => call radix 7 8 (NLAPolynomialHalfGcdProgram.rootProgram radix)
  | 8 => call radix 8 9 (program finishAssignments)
  | _ => [.halt]

def frontendProgram (radix : ℕ) : Program := (List.range 10).flatMap (block radix)
def beforeBlocks (radix b : ℕ) : Program := ((List.range 10).take b).flatMap (block radix)
def afterBlocks (radix b : ℕ) : Program := ((List.range 10).drop (b+1)).flatMap (block radix)

def callResult (radix b next : ℕ) (s : MachineState) : MachineState :=
  {relocateState (address radix b) s with pc := address radix next}

def prepared (radix b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
  callResult radix b next (run args {s with pc := 0})

theorem block_length (radix b : ℕ) (hb : b < 10) :
    (block radix b).length = (blockLengths radix).getD b 0 := by
  interval_cases b <;> simp [block,blockLengths,call]

theorem root_split (radix b : ℕ) (hb : b < 10) :
    frontendProgram radix = beforeBlocks radix b++block radix b++afterBlocks radix b := by
  have hr : b < (List.range 10).length := by simpa using hb
  have h := congrArg (List.flatMap (block radix)) (List.take_append_drop b (List.range 10)).symm
  rw [List.drop_eq_getElem_cons hr] at h
  simpa only [frontendProgram,beforeBlocks,afterBlocks,List.flatMap_append,List.flatMap_cons,
    List.getElem_range,List.append_assoc] using h

theorem beforeBlocks_length (radix b : ℕ) (hb : b ≤ 10) :
    (beforeBlocks radix b).length = address radix b := by
  induction b with
  | zero => simp [beforeBlocks,address]
  | succ b ih =>
    have hb' : b < 10 := by omega
    have hr : b < (List.range 10).length := by simpa using hb'
    have hl : b < (blockLengths radix).length := by simpa [blockLengths] using hb'
    have prev := ih (by omega)
    have len := block_length radix b hb'
    simp only [beforeBlocks,List.take_succ_eq_append_getElem hr,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,List.getElem_range]
    change (beforeBlocks radix b).length+(block radix b).length = address radix (b+1)
    rw [prev,len]
    change ((blockLengths radix).take b).sum+(blockLengths radix).getD b 0 = ((blockLengths radix).take (b+1)).sum
    rw [List.take_succ_eq_append_getElem hl,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,
      List.getD_eq_getElem (blockLengths radix) 0 hl]

theorem block_instruction (radix b j : ℕ) (hb : b < 10) (hj : j < (block radix b).length) :
    (frontendProgram radix)[address radix b+j]? = (block radix b)[j]? := by
  rw [root_split radix b hb]
  have h := NLAPolynomialRowProductMachine.getElem_middle (beforeBlocks radix b) (block radix b) (afterBlocks radix b) j hj
  simpa only [beforeBlocks_length radix b (by omega)] using h

theorem root_at_call (radix b next : ℕ) (kernel : Program) (hb : b < 10)
    (hBlock : block radix b = call radix b next kernel) :
    frontendProgram radix = embedProgram (beforeBlocks radix b) kernel (afterBlocks radix b)
      (.copy 0 0 (address radix next)) := by
  rw [root_split radix b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length radix b (by omega)]

theorem execute_call (radix b next : ℕ) (kernel : Program) (hb : b < 10)
    (hBlock : block radix b = call radix b next kernel) (s result : MachineState)
    (hpc : s.pc = address radix b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc := 0} = some result) (hh : Halted kernel result) :
    execute (frontendProgram radix) (ticks+1) s = some (callResult radix b next result) := by
  have hs : relocateState (beforeBlocks radix b).length {s with pc := 0} = s := by
    rw [beforeBlocks_length radix b (by omega)]
    change {s with pc := address radix b+0} = s
    rw [Nat.add_zero,←hpc]
  have hExec := embedProgram_execute (beforeBlocks radix b) kernel (afterBlocks radix b)
    (.copy 0 0 (address radix next)) ticks {s with pc := 0} result he
  rw [hs,←root_at_call radix b next kernel hb hBlock] at hExec
  have hFetch := embedProgram_halt_target (beforeBlocks radix b) kernel (afterBlocks radix b)
    (.copy 0 0 (address radix next)) result hh
  rw [←root_at_call radix b next kernel hb hBlock,beforeBlocks_length radix b (by omega)] at hFetch
  rw [beforeBlocks_length radix b (by omega)] at hExec
  have jump : execute (frontendProgram radix) 1 (relocateState (address radix b) result) =
      some (callResult radix b next result) := by simp [execute,step,hFetch,callResult]
  exact NLAScalarTrialSelector.execute_trans _ ticks 1 s _ _ hExec jump

theorem root_halted (radix : ℕ) (s : MachineState) (hpc : s.pc = address radix 9) :
    Halted (frontendProgram radix) s := by
  have h := block_instruction radix 9 0 (by decide) (by simp [block])
  simpa only [Halted,hpc,Nat.add_zero,block,List.getElem?_cons_zero] using h

end NLAPolynomialHalfGcdRawFrontProgram
end
