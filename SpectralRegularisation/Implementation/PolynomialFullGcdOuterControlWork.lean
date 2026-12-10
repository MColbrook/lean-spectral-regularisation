module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterBaseWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterPositiveWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterProbeInvariantWork

@[expose] public section

/-! One fixed finite controller for all outer iterations. Both actual branches
include the matrix join. The mathematical loop invariant and its degree
measure are proof-side data, never instruction operands or input oracles. -/
noncomputable section
set_option maxRecDepth 32768
namespace NLAPolynomialFullGcdOuterControl
open DeterministicSpectralRegularisation NLANaturalIndexCode

def blockLengths (power : ℕ) : List ℕ := [
 NLAPolynomialFullGcdOuterInitial.initializeProgram.length,
 (NLAPolynomialFullGcdOuterProbe.probeProgram power).length,1,
 (NLAPolynomialFullGcdOuterPositive.positiveProgram power).length,
 (NLAPolynomialFullGcdOuterBase.baseProgram (2^power)).length,1,
 (program NLAPolynomialFullGcdOuterProgram.returnAssignments).length,1]
def address (power b : ℕ) : ℕ := ((blockLengths power).take b).sum
def call (power b next : ℕ) (kernel : Program) : Program :=
 kernel.map (relocateInstruction (address power b) (.copy 0 0 (address power next)))
def block (power : ℕ) : ℕ → Program
 | 0 => call power 0 1 NLAPolynomialFullGcdOuterInitial.initializeProgram
 | 1 => call power 1 2 (NLAPolynomialFullGcdOuterProbe.probeProgram power)
 | 2 => [.indexBranchLT 15040 15022 (address power 3) (address power 4)]
 | 3 => call power 3 5 (NLAPolynomialFullGcdOuterPositive.positiveProgram power)
 | 4 => call power 4 5 (NLAPolynomialFullGcdOuterBase.baseProgram (2^power))
 | 5 => [.indexBranchLT 15040 15022 (address power 1) (address power 6)]
 | 6 => call power 6 7 (program NLAPolynomialFullGcdOuterProgram.returnAssignments)
 | _ => [.halt]
def rootProgram (power : ℕ) : Program := (List.range 8).flatMap (block power)
def beforeBlocks (power b : ℕ) : Program := ((List.range 8).take b).flatMap (block power)
def afterBlocks (power b : ℕ) : Program := ((List.range 8).drop (b+1)).flatMap (block power)

theorem block_length (power b : ℕ) (hb : b < 8) :
    (block power b).length = (blockLengths power).getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem root_split (power b : ℕ) (hb : b < 8) :
    rootProgram power = beforeBlocks power b ++ block power b ++ afterBlocks power b := by
  have hr : b < (List.range 8).length := by simpa using hb
  have h := congrArg (List.flatMap (block power)) (List.take_append_drop b (List.range 8)).symm
  rw [List.drop_eq_getElem_cons hr] at h
  simpa only [rootProgram,beforeBlocks,afterBlocks,List.flatMap_append,List.flatMap_cons,
    List.getElem_range,List.append_assoc] using h

theorem beforeBlocks_length (power b : ℕ) (hb : b ≤ 8) :
    (beforeBlocks power b).length = address power b := by
  induction b with
  | zero => simp [beforeBlocks,address]
  | succ b ih =>
    have hb' : b < 8 := by omega
    have hr : b < (List.range 8).length := by simpa using hb'
    have hl : b < (blockLengths power).length := by simpa [blockLengths] using hb'
    have prev := ih (by omega)
    have len := block_length power b hb'
    simp only [beforeBlocks,List.take_succ_eq_append_getElem hr,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,List.getElem_range]
    change (beforeBlocks power b).length+(block power b).length = address power (b+1)
    rw [prev,len]
    change ((blockLengths power).take b).sum+(blockLengths power).getD b 0 =
      ((blockLengths power).take (b+1)).sum
    rw [List.take_succ_eq_append_getElem hl,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,
      List.getD_eq_getElem (blockLengths power) 0 hl]

theorem block_instruction (power b j : ℕ) (hb : b < 8) (hj : j < (block power b).length) :
    (rootProgram power)[address power b+j]? = (block power b)[j]? := by
  rw [root_split power b hb]
  have h := NLAPolynomialRowProductMachine.getElem_middle
    (beforeBlocks power b) (block power b) (afterBlocks power b) j hj
  simpa only [beforeBlocks_length power b (by omega)] using h

theorem root_as_call (power b next : ℕ) (kernel : Program) (hb : b < 8)
    (hBlock : block power b = call power b next kernel) :
    rootProgram power = embedProgram (beforeBlocks power b) kernel (afterBlocks power b)
      (.copy 0 0 (address power next)) := by
  rw [root_split power b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length power b (by omega)]

def callResult (power b next : ℕ) (result : MachineState) : MachineState :=
  {relocateState (address power b) result with pc := address power next}

theorem execute_call (power b next : ℕ) (kernel : Program) (hb : b < 8)
    (hBlock : block power b = call power b next kernel) (s result : MachineState)
    (hpc : s.pc = address power b) (ticks : ℕ)
    (he : execute kernel ticks {s with pc := 0} = some result) (hh : Halted kernel result) :
    execute (rootProgram power) (ticks+1) s = some (callResult power b next result) := by
  have hs : relocateState (beforeBlocks power b).length {s with pc := 0} = s := by
    rw [beforeBlocks_length power b (by omega)]
    change {s with pc := address power b+0} = s
    rw [Nat.add_zero,←hpc]
  have hExec := embedProgram_execute (beforeBlocks power b) kernel (afterBlocks power b)
    (.copy 0 0 (address power next)) ticks {s with pc := 0} result he
  rw [hs,←root_as_call power b next kernel hb hBlock] at hExec
  have hFetch := embedProgram_halt_target (beforeBlocks power b) kernel (afterBlocks power b)
    (.copy 0 0 (address power next)) result hh
  rw [←root_as_call power b next kernel hb hBlock,beforeBlocks_length power b (by omega)] at hFetch
  rw [beforeBlocks_length power b (by omega)] at hExec
  have jump : execute (rootProgram power) 1 (relocateState (address power b) result) =
      some (callResult power b next result) := by
    simp [execute,step,hFetch,callResult]
  exact NLAScalarTrialSelector.execute_trans _ ticks 1 s _ _ hExec jump

theorem branch_execute (power : ℕ) (s : MachineState) (hpc : s.pc=address power 2)
    (hZero : s.indices 15040=0) :
    execute (rootProgram power) 1 s=some
      {s with pc:=if 0 < s.indices 15022 then address power 3 else address power 4} := by
  have h:=block_instruction power 2 0 (by decide) (by simp [block])
  simp only [block,List.getElem?_cons_zero,Nat.add_zero] at h
  simp [execute,step,hpc,h,hZero]

theorem repeat_execute (power : ℕ) (s : MachineState) (hpc : s.pc=address power 5)
    (hZero : s.indices 15040=0) :
    execute (rootProgram power) 1 s=some
      {s with pc:=if 0 < s.indices 15022 then address power 1 else address power 6} := by
  have h:=block_instruction power 5 0 (by decide) (by simp [block])
  simp only [block,List.getElem?_cons_zero,Nat.add_zero] at h
  simp [execute,step,hpc,h,hZero]

theorem root_halted (power : ℕ) (s : MachineState) (hpc : s.pc=address power 7) :
    Halted (rootProgram power) s := by
  have h:=block_instruction power 7 0 (by decide) (by simp [block])
  simpa only [Halted,hpc,Nat.add_zero,block,List.getElem?_cons_zero] using h

theorem callResult_reset (power b next : ℕ) (s : MachineState) :
    {callResult power b next s with pc:=0}= {s with pc:=0} := by rfl

theorem callResult_invariant (power b next size cut : ℕ)
    (originalF originalG f g : Polynomial ℂ) (s : MachineState)
    (h : NLAPolynomialFullGcdOuterInvariant.LoopInvariant originalF originalG size cut f g s) :
    NLAPolynomialFullGcdOuterInvariant.LoopInvariant originalF originalG size cut f g (callResult power b next s) := by
  change NLAPolynomialFullGcdOuterInvariant.LoopInvariant originalF originalG size cut f g
    {s with pc:=address power next}
  exact NLAPolynomialFullGcdOuterPc.invariant_with_pc h _

theorem callResult_probe (power b next : ℕ) (f g : Polynomial ℂ) (s : MachineState)
    (h : NLAPolynomialFullGcdOuterProbeInvariant.ProbeOutput f g s) :
    NLAPolynomialFullGcdOuterProbeInvariant.ProbeOutput f g (callResult power b next s) := by
  rcases h with ⟨a,b,c,d,e,f1,g1,h1,i,j⟩
  exact ⟨a,b,c,d,e,f1,g1,h1,i,j⟩

end NLAPolynomialFullGcdOuterControl
end
