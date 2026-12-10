module

public import SpectralRegularisation.Implementation.FastWeightedPhaseProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFastWeightedPhaseMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastWeightedPhaseProgram

def frontState (k : ℕ) (s : MachineState) : MachineState :=
  {s with pc:=address k 1,registers:=Function.update s.registers 50 (s.registers 43)}

theorem front_execute (k : ℕ) (s : MachineState) (hp : s.pc=0) :
    execute (phaseProgram k) 1 s=some (frontState k s) := by
  have hf : (phaseProgram k)[0]?=some (.copy 50 43 (address k 1)) := rfl
  simp [execute,step,hp,hf,frontState]

def radialJump (k : ℕ) (s : MachineState) : MachineState := {s with pc:=address k 2}

theorem radialReturn_execute (k : ℕ) (s : MachineState)
    (hf : (phaseProgram k)[s.pc]?=some (radialReturn k)) :
    execute (phaseProgram k) 1 s=some (radialJump k s) := by
  simp [execute,step,hf,radialReturn,radialJump]

def pointReady (k : ℕ) (s : MachineState) : MachineState :=
  let re:=Function.update s.registers 46 (s.registers 4)
  let re:=Function.update re 47 (s.registers 5)
  let re:=Function.update re 41 (s.registers 4)
  let re:=Function.update re 42 (s.registers 5)
  {s with pc:=address k 3,registers:=Function.update re 43 (s.registers 50)}

theorem point_execute (k : ℕ) (s : MachineState) (hp : s.pc=address k 2) :
    execute (phaseProgram k) 5 s=some (pointReady k s) := by
  have hf (i : ℕ) (hi : i<5) : (phaseProgram k)[address k 2+i]?=(savePoint k)[i]? := by
    rw [program_split k 2 (by decide),List.append_assoc,
      List.getElem?_append_right (by rw [beforeBlocks_length k 2 (by decide)];omega),
      beforeBlocks_length k 2 (by decide),Nat.add_sub_cancel_left]
    exact List.getElem?_append_left (by simpa [block,savePoint] using hi)
  have h0:=hf 0 (by decide);have h1:=hf 1 (by decide);have h2:=hf 2 (by decide)
  have h3:=hf 3 (by decide);have h4:=hf 4 (by decide)
  simp only [Nat.add_zero] at h0
  norm_num [savePoint] at h0 h1 h2 h3 h4
  simp [execute,step,hp,h0,h1,h2,h3,h4,pointReady]

def evaluationReady (k : ℕ) (s : MachineState) : MachineState :=
  {run evaluationAssignments {s with pc:=0} with pc:=address k 4}

theorem evaluation_execute (k : ℕ) (s : MachineState) (hp : s.pc=address k 3) :
    execute (phaseProgram k) 10 s=some (evaluationReady k s) := by
  obtain ⟨he,hh,hpf⟩:=program_correct evaluationAssignments {s with pc:=0} rfl
  have hstart : relocateState (beforeBlocks k 3).length {s with pc:=0}=s := by
    cases s;simp_all only [relocateState,beforeBlocks_length k 3 (by decide),Nat.add_zero]
  have hc:=embedProgram_execute (beforeBlocks k 3) (program evaluationAssignments) (afterBlocks k 3)
    (.copy 0 0 (address k 4)) 9 {s with pc:=0} _ he
  rw [hstart,←as_evaluation_embed] at hc
  have hs:=embedProgram_halt_target (beforeBlocks k 3) (program evaluationAssignments) (afterBlocks k 3)
    (.copy 0 0 (address k 4)) _ hh
  rw [←as_evaluation_embed] at hs
  change (phaseProgram k)[(beforeBlocks k 3).length+(run evaluationAssignments {s with pc:=0}).pc]?=
    some (.copy 0 0 (address k 4)) at hs
  change execute (phaseProgram k) (9+1) s=some (evaluationReady k s)
  rw [execute_add,hc,Option.bind_some]
  simp [execute,step,hs,evaluationReady,relocateState]

theorem evaluation_inputs (k N Q m M ps qs nodes E : ℕ) (s : MachineState)
    (hN : s.indices 40400=N) (hQ : s.indices 40401=Q) (hm : s.indices 40402=m)
    (hM : s.indices 40403=M) (hP : s.indices 40404=ps) (hQS : s.indices 40405=qs)
    (hNodes : s.indices 40406=nodes) (hE : s.indices 40101=E) :
    NLAPhaseTwinEvaluationMetadata.Inputs N Q m ps qs nodes E M (evaluationReady k s) := by
  constructor <;> simp [evaluationReady,run,evaluationAssignments,applyAssignment,destination,value,
    hN,hQ,hm,hM,hP,hQS,hNodes,hE]

theorem evaluation_high (k i : ℕ) (s : MachineState) (hi : 40500 ≤ i) :
    (evaluationReady k s).indices i=s.indices i := by
  apply run_index_outside evaluationAssignments {s with pc:=0} i
  simp [evaluationAssignments,destination];omega

def outputState (k : ℕ) (s : MachineState) : MachineState :=
  let re:=Function.update s.registers 4 (s.registers 50*s.registers 4)
  {s with pc:=address k 5+1,registers:=Function.update re 5 (s.registers 50*s.registers 5)}

theorem output_execute (k : ℕ) (s : MachineState)
    (hf : (phaseProgram k)[s.pc]?=some (twinReturn k)) :
    execute (phaseProgram k) 2 s=some (outputState k s) ∧ Halted (phaseProgram k) (outputState k s) := by
  have hTail (i : ℕ) (hi : i<2) : (phaseProgram k)[address k 5+i]?=(block k 5)[i]? := by
    rw [program_split k 5 (by decide),List.append_assoc,
      List.getElem?_append_right (by rw [beforeBlocks_length k 5 (by decide)];omega),
      beforeBlocks_length k 5 (by decide),Nat.add_sub_cancel_left]
    exact List.getElem?_append_left (by simpa [block] using hi)
  have ht:=hTail 0 (by decide)
  have hh:=hTail 1 (by decide)
  simp only [Nat.add_zero] at ht
  norm_num only [block,List.getElem?_cons_zero,List.getElem?_cons_succ] at ht hh
  constructor
  · simp [execute,step,hf,twinReturn,ht,outputState]
  · simpa only [Halted,outputState] using hh

theorem output_value (k : ℕ) (s : MachineState) :
    (⟨(outputState k s).registers 4,(outputState k s).registers 5⟩:ℂ)=
      (s.registers 50:ℂ)*(⟨s.registers 4,s.registers 5⟩:ℂ) := by
  apply Complex.ext <;> simp [outputState,Complex.mul_re,Complex.mul_im]

end NLAFastWeightedPhaseMachine
