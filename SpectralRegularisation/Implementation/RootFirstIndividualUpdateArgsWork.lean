module

public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseEndpointWork
public import SpectralRegularisation.Implementation.IndividualComplexRankOneUpdatePublicWork

@[expose] public section

/-! Store the actual phase scalar in two fresh cells, reserve both cells,
and pass the physical matrix and adjusted vector addresses to the update. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualUpdate
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence

def spillProgram : Program := [
  .indexLiteral 127201 1 1,.indexAdd 127202 31 127201 2,.write 31 127040 3,
  .write 127202 127041 4,.halt]

def spilled (a : MachineState) : MachineState :=
  {a with pc:=4
          indices:=Function.update (Function.update a.indices 127201 1) 127202 (a.indices 31+1)
          memory:=Function.update (Function.update a.memory (a.indices 31) (a.registers 127040))
              (a.indices 31+1) (a.registers 127041)}

theorem spill_exec (a : MachineState) (pc : a.pc=0) :
    execute spillProgram 4 a=some (spilled a) ∧ Halted spillProgram (spilled a) := by
  constructor
  · simp [execute,step,spillProgram,spilled,pc,Function.update]
  · rfl

theorem spill_scalar (a : MachineState) :
    NLAPolynomialDegree.readComplex (spilled a).memory (a.indices 31) 0=⟨a.registers 127040,a.registers 127041⟩ := by
  apply Complex.ext <;> simp [NLAPolynomialDegree.readComplex,spilled]

theorem spill_prefix (a : MachineState) (i : ℕ) (hi : i<a.indices 31) :
    (spilled a).memory i=a.memory i := by
  simp [spilled,Function.update_of_ne hi.ne,Function.update_of_ne (by omega : i≠a.indices 31+1)]

def args (proxy : Bool) : List Assignment :=
  [.literal 127203 0,.literal 127204 2,.add 127205 111013 127203,
   .add 111001 (if proxy then 118000 else 120001) 127203,
   .add 111002 110014 127203,.add 111003 110015 127203,
   .add 111004 31 127203,.add 31 111004 127204]

def prepared (proxy : Bool) (a : MachineState) := run (args proxy) {(spilled a) with pc:=0}

theorem args_words (proxy : Bool) (a : MachineState) :
    let b:=prepared proxy a
    b.indices 111001=a.indices (if proxy then 118000 else 120001) ∧
      b.indices 111002=a.indices 110014 ∧ b.indices 111003=a.indices 110015 ∧
      b.indices 111004=a.indices 31 ∧ b.indices 31=a.indices 31+2 ∧
      b.indices 127205=a.indices 111013 ∧ b.indices 0=a.indices 0 := by
  cases proxy <;> simp [prepared,args,run,applyAssignment,destination,value,spilled,Function.update]

theorem prepared_frame (proxy : Bool) (a : MachineState) (i : ℕ) (h : i < 111001 ∨ 111004 < i)
    (hi : i < 127201 ∨ 127205 < i) (h31 : i≠31) :
    (prepared proxy a).indices i=a.indices i := by
  unfold prepared
  rw [run_index_outside]
  · simp [spilled,Function.update_of_ne (by omega : i≠127201),Function.update_of_ne (by omega : i≠127202)]
  · intro e he
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega

theorem prepared_reals (proxy : Bool) (a : MachineState) :
    (prepared proxy a).registers=a.registers := run_reals _ _

theorem prepared_memory (proxy : Bool) (a : MachineState) :
    (prepared proxy a).memory=(spilled a).memory := run_memory _ _

def prepareProgram (proxy : Bool) := sequenceProgram spillProgram (program (args proxy))

theorem prepare_exec (proxy : Bool) (a : MachineState) (pc : a.pc=0) :
    ∃ f,execute (prepareProgram proxy) 13 a=some f ∧ Halted (prepareProgram proxy) f ∧
      f.indices=(prepared proxy a).indices ∧ f.memory=(prepared proxy a).memory ∧ f.registers=a.registers := by
  obtain ⟨es,hs⟩:=spill_exec a pc
  have ha:=NLANaturalIndexCode.program_correct (args proxy) {(spilled a) with pc:=0} rfl
  have seq:=execute_sequence spillProgram (program (args proxy)) a (spilled a) (prepared proxy a)
    4 (args proxy).length es hs ha.1
  exact ⟨_,seq,halted_sequence _ _ _ ha.2.1,rfl,rfl,prepared_reals proxy a⟩

end NLARootFirstIndividualUpdate
end
