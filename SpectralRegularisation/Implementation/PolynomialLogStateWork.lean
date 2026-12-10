module

public import SpectralRegularisation.Implementation.PolynomialLogCallsWork

@[expose] public section

noncomputable section
namespace NLAPolynomialLogState
open DeterministicSpectralRegularisation NLAPolynomialLogProgram NLAPolynomialLogSetup
open NLAPolynomialLogLayout

structure InputData (M N source output B : ℕ) (s : MachineState) : Prop where
  sourceCount : s.indices 4500=M
  targetCount : s.indices 4501=N
  sourcePointer : s.indices 4502=source
  outputPointer : s.indices 4503=output
  workspace : s.indices 4504=B

theorem InputData.transfer (M N source output B : ℕ) (s t : MachineState)
    (h : InputData M N source output B s)
    (hi : ∀ r, 4500≤r → r≤4504 → t.indices r=s.indices r) : InputData M N source output B t := by
  exact {
    sourceCount := (hi 4500 (by decide) (by decide)).trans h.sourceCount
    targetCount := (hi 4501 (by decide) (by decide)).trans h.targetCount
    sourcePointer := (hi 4502 (by decide) (by decide)).trans h.sourcePointer
    outputPointer := (hi 4503 (by decide) (by decide)).trans h.outputPointer
    workspace := (hi 4504 (by decide) (by decide)).trans h.workspace }

structure PadData (k M N source output B P : ℕ) (s : MachineState)
    extends InputData M N source output B s : Prop where
  capacity : s.indices 4510=P
  two : s.indices 4511=2
  derivativePointer : s.indices 4514=derivativeBase k P B
  twice : s.indices 4516=2*P
  padPointer : s.indices 4517=padBase k P B

theorem PadData.transfer (k M N source output B P : ℕ) (s t : MachineState)
    (h : PadData k M N source output B P s)
    (hi : ∀ r, 4500≤r → r≤4517 → t.indices r=s.indices r) : PadData k M N source output B P t := by
  exact {
    toInputData := InputData.transfer M N source output B s t h.toInputData (by intro r hLo hHi;exact hi r hLo (by omega))
    capacity := (hi 4510 (by decide) (by decide)).trans h.capacity
    two := (hi 4511 (by decide) (by decide)).trans h.two
    derivativePointer := (hi 4514 (by decide) (by decide)).trans h.derivativePointer
    twice := (hi 4516 (by decide) (by decide)).trans h.twice
    padPointer := (hi 4517 (by decide) (by decide)).trans h.padPointer }

theorem setup_input_frame (k b next : ℕ) (assignments : List NLANaturalIndexCode.Assignment) (s : MachineState)
    (hWhich : assignments=derivativeAssignments k ∨ assignments=padAssignments ∨
      assignments=productAssignments ∨ assignments=integrationAssignments) :
    ∀ r, 4500≤r → r≤4504 → (prepared k b next assignments s).indices r=s.indices r := by
  intro r hLo hHi
  apply setup_index
  rcases hWhich with rfl|rfl|rfl|rfl <;>
    simp [derivativeAssignments,padAssignments,productAssignments,integrationAssignments,NLANaturalIndexCode.destination] <;> omega

theorem setup_pad_frame (k b next : ℕ) (assignments : List NLANaturalIndexCode.Assignment) (s : MachineState)
    (hWhich : assignments=productAssignments ∨ assignments=integrationAssignments) :
    ∀ r, 4500≤r → r≤4517 → (prepared k b next assignments s).indices r=s.indices r := by
  intro r hLo hHi
  apply setup_index
  rcases hWhich with rfl|rfl <;>
    simp [productAssignments,integrationAssignments,NLANaturalIndexCode.destination] <;> omega

end NLAPolynomialLogState
