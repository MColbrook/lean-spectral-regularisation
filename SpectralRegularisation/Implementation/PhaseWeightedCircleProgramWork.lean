module

public import SpectralRegularisation.Implementation.PhaseWeightCallerWork
public import SpectralRegularisation.Implementation.PhaseMultipointCallerWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseWeightedCircleProgram
open DeterministicSpectralRegularisation

def weightLength (k : ℕ) : ℕ := (NLAPhaseWeightProgram.weightProgram k).length

def weightStop (k : ℕ) : Instruction := .indexLiteral 40100 0 (weightLength k)

def weightPrefix (k : ℕ) : Program :=
  (NLAPhaseWeightProgram.weightProgram k).map (relocateInstruction 0 (weightStop k))

def setup (k : ℕ) : Program :=
  [.indexAdd 40101 17 40100 (weightLength k+1),.literal 40 1 (weightLength k+2)]

def beforePhase (k : ℕ) : Program := weightPrefix k++setup k

def weightedCircleProgram (k : ℕ) : Program :=
  embedProgram (beforePhase k) (NLAPhaseMultipointProgram.phaseProgram k) [] .halt

def phaseReady (k : ℕ) (s : MachineState) : MachineState :=
  {s with
    pc:=weightLength k+2,
    indices:=Function.update (Function.update s.indices 40100 0) 40101 (s.indices 17),
    registers:=Function.update s.registers 40 1}

def wholeClock (k K A : ℕ) : ℕ :=
  NLAPhaseWeightExecution.weightClock k K A+3+
    NLAPhaseMultipointExecution.phaseClock k (NLAPhaseWeightLayout.outputCount K A)

def wholeEnd (k K A B : ℕ) : ℕ :=
  max (NLAPhaseWeightLayout.workspaceEnd k K A B)
    (NLAPhaseMultipointExecution.phaseEnd k (NLAPhaseWeightLayout.outputCount K A)
      (NLAPhaseWeightLayout.workspaceEnd k K A B))

theorem beforePhase_length (k : ℕ) : (beforePhase k).length=weightLength k+2 := by
  simp [beforePhase,weightPrefix,setup,weightLength]

theorem program_length (k : ℕ) :
    (weightedCircleProgram k).length=(NLAToomRootProgram.rootProgram k).length+
      (NLAPolynomialMultipointProgram.rootProgram k).length+265 := by
  simp [weightedCircleProgram,embedProgram,beforePhase_length,weightLength,
    NLAPhaseWeightProgram.weightProgram_length,NLAPhaseMultipointProgram.phaseProgram_length]
  omega

theorem as_weight_embed (k : ℕ) : weightedCircleProgram k=
    embedProgram [] (NLAPhaseWeightProgram.weightProgram k)
      (setup k++(NLAPhaseMultipointProgram.phaseProgram k).map
        (relocateInstruction (weightLength k+2) .halt)) (weightStop k) := by
  simp [weightedCircleProgram,embedProgram,beforePhase,weightPrefix,beforePhase_length,
    weightLength,setup,List.append_assoc]

theorem setup_execute (k : ℕ) (s : MachineState)
    (hf : (weightedCircleProgram k)[s.pc]?=some (weightStop k)) :
    execute (weightedCircleProgram k) 3 s=some (phaseReady k s) := by
  have hsplit : weightedCircleProgram k=weightPrefix k++setup k++
      (NLAPhaseMultipointProgram.phaseProgram k).map
        (relocateInstruction (weightLength k+2) .halt) := by
    simp [weightedCircleProgram,embedProgram,beforePhase,beforePhase_length,setup,weightPrefix,weightLength,List.append_assoc]
  have hlen : (weightPrefix k).length=weightLength k := by simp [weightPrefix,weightLength]
  have h0 : (weightedCircleProgram k)[weightLength k]?=some
      (.indexAdd 40101 17 40100 (weightLength k+1)) := by
    rw [hsplit,List.append_assoc,List.getElem?_append_right (by omega)]
    simp [hlen,setup]
  have h1 : (weightedCircleProgram k)[weightLength k+1]?=some
      (.literal 40 1 (weightLength k+2)) := by
    rw [hsplit,List.append_assoc,List.getElem?_append_right (by omega)]
    simp [hlen,setup]
  simp [execute,step,hf,weightStop,h0,h1,phaseReady]

end NLAPhaseWeightedCircleProgram
