module

public import SpectralRegularisation.Implementation.PolynomialExpNonlinearCallsWork

@[expose] public section

noncomputable section
namespace NLAPolynomialExpState
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAPolynomialExpProgram NLAPolynomialExpSetup NLAPolynomialExpLayout

structure InputData (M N source output B : ℕ) (s : MachineState) : Prop where
  sourceCount : s.indices 5000=M
  targetCount : s.indices 5001=N
  sourcePointer : s.indices 5002=source
  outputPointer : s.indices 5003=output
  workspace : s.indices 5004=B

theorem InputData.transfer (M N source output B : ℕ) (s t : MachineState)
    (h : InputData M N source output B s)
    (hi : ∀ r, 5000≤r → r≤5004 → t.indices r=s.indices r) : InputData M N source output B t :=
  ⟨(hi 5000 (by decide) (by decide)).trans h.sourceCount,
   (hi 5001 (by decide) (by decide)).trans h.targetCount,
   (hi 5002 (by decide) (by decide)).trans h.sourcePointer,
   (hi 5003 (by decide) (by decide)).trans h.outputPointer,
   (hi 5004 (by decide) (by decide)).trans h.workspace⟩

structure RoundData (k d B : ℕ) (s : MachineState) : Prop where
  capacity : s.indices 5010=2^d
  depth : s.indices 5011=d
  twice : s.indices 5013=2*(2^d)
  currentPointer : s.indices 5014=currentBase (2^d) B
  logPointer : s.indices 5015=logBase (2^d) B
  productPointer : s.indices 5016=productBase (2^d) B
  logWorkspacePointer : s.indices 5017=logWorkspace k (2^d) B
  endPointer : s.indices 5018=workspaceEnd k (2^d) B
  one : s.indices 5020=1

theorem RoundData.transfer (k d B : ℕ) (s t : MachineState) (h : RoundData k d B s)
    (hi : ∀ r, 5010≤r → r≤5020 → r≠5019 → t.indices r=s.indices r) : RoundData k d B t :=
  ⟨(hi 5010 (by decide) (by decide) (by decide)).trans h.capacity,
   (hi 5011 (by decide) (by decide) (by decide)).trans h.depth,
   (hi 5013 (by decide) (by decide) (by decide)).trans h.twice,
   (hi 5014 (by decide) (by decide) (by decide)).trans h.currentPointer,
   (hi 5015 (by decide) (by decide) (by decide)).trans h.logPointer,
   (hi 5016 (by decide) (by decide) (by decide)).trans h.productPointer,
   (hi 5017 (by decide) (by decide) (by decide)).trans h.logWorkspacePointer,
   (hi 5018 (by decide) (by decide) (by decide)).trans h.endPointer,
   (hi 5020 (by decide) (by decide) (by decide)).trans h.one⟩

theorem setup_data_frame (k b next : ℕ) (args : List NLANaturalIndexCode.Assignment) (s : MachineState)
    (hWhich : args=zeroAssignments ∨ args=firstIncrementAssignments ∨ args=logAssignments ∨ args=axpyAssignments ∨
      args=correctionIncrementAssignments ∨ args=correctionAssignments ∨ args=productAssignments ∨
      args=padAssignments ∨ args=advanceAssignments ∨ args=finalPadAssignments ∨ args=returnAssignments) :
    ∀ r, 5000≤r → r≤5020 → r≠5019 → (prepared k b next args s).indices r=s.indices r := by
  intro r hLo hHi hCounter
  apply setup_index
  rcases hWhich with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [zeroAssignments,firstIncrementAssignments,logAssignments,axpyAssignments,correctionIncrementAssignments,
      correctionAssignments,productAssignments,padAssignments,advanceAssignments,finalPadAssignments,
      returnAssignments,NLANaturalIndexCode.destination] <;> omega

theorem setup_counter_frame (k b next : ℕ) (args : List NLANaturalIndexCode.Assignment) (s : MachineState)
    (hWhich : args=zeroAssignments ∨ args=firstIncrementAssignments ∨ args=logAssignments ∨ args=axpyAssignments ∨
      args=correctionIncrementAssignments ∨ args=correctionAssignments ∨ args=productAssignments ∨
      args=padAssignments ∨ args=finalPadAssignments ∨ args=returnAssignments) :
    (prepared k b next args s).indices 5019=s.indices 5019 := by
  apply setup_index
  rcases hWhich with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [zeroAssignments,firstIncrementAssignments,logAssignments,axpyAssignments,correctionIncrementAssignments,
      correctionAssignments,productAssignments,padAssignments,finalPadAssignments,
      returnAssignments,NLANaturalIndexCode.destination]

theorem words_before_frame (a count stop : ℕ) (s t : MachineState) (hEnd : a+2*count≤stop)
    (hm : ∀ z, z<stop → t.memory z=s.memory z) :
    ∀ i<count, readComplex t.memory a i=readComplex s.memory a i := by
  intro i hi
  exact NLAPolynomialPadCopy.readComplex_congr a i (hm _ (by omega)) (hm _ (by omega))

theorem words_after_frame (a count stop : ℕ) (s t : MachineState) (hStart : stop≤a)
    (hm : ∀ z, stop≤z → t.memory z=s.memory z) :
    ∀ i<count, readComplex t.memory a i=readComplex s.memory a i := by
  intro i hi
  exact NLAPolynomialPadCopy.readComplex_congr a i (hm _ (by omega)) (hm _ (by omega))

end NLAPolynomialExpState
