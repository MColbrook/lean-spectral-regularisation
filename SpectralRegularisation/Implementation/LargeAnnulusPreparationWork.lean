module

public import SpectralRegularisation.Implementation.SmallAnnulusOffsetWork

@[expose] public section

/-! Actual preparation between the three large-degree shell queries.
The old bounded-degree offset programs and their RAM model are reused with
attribution to SmallAnnulusOffsetWork. The extra instructions cache the
ordinary returned shell endpoints. The final straight-line program computes
all squared interval midpoints and widths from those endpoint words; none
of those derived quantities is an input oracle. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
namespace NLALargeAnnulusPreparation
open DeterministicSpectralRegularisation NLAAnnulusQuerySetup NLASmallAnnulusOffset

def realOffsetProgram : Program := [
  .copy 4704 0 1,
  .copy 4700 4600 2,.copy 4701 4601 3,.copy 4702 1 4,
  .literal 4703 2 5,.mul 4703 4703 4702 6,
  .add 0 4700 4703 7,.copy 1 4701 8,
  .indexLiteral 4804 0 9,.indexAdd 0 4600 4804 10,
  .indexAdd 15 4601 4804 11,.indexAdd 17 4602 4804 12,
  .indexAdd 197 4603 4804 13,.halt]

def realOffsetState (s : MachineState) : MachineState :=
  let cached : MachineState := {s with registers:=Function.update s.registers 4704 (s.registers 0)}
  {NLASmallAnnulusOffset.realOffsetState cached with pc:=13}

def imaginaryOffsetProgram : Program := [
  .copy 4705 0 1,.copy 4706 1 2,
  .literal 4703 2 3,.mul 4703 4703 4702 4,
  .copy 0 4700 5,.add 1 4701 4703 6,
  .indexLiteral 4804 0 7,.indexAdd 0 4600 4804 8,
  .indexAdd 15 4601 4804 9,.indexAdd 17 4602 4804 10,
  .indexAdd 197 4603 4804 11,.halt]

def imaginaryOffsetState (s : MachineState) : MachineState :=
  let g:=Function.update s.registers 4705 (s.registers 0)
  let cached : MachineState := {s with registers:=Function.update g 4706 (s.registers 1)}
  {NLASmallAnnulusOffset.imaginaryOffsetState cached with pc:=11}

def squarePreparationProgram : Program := [
  .literal 21 2 1,
  .mul 22 0 0 2,.mul 23 1 1 3,.add 5 22 23 4,.div 5 5 21 5,
  .sub 8 23 22 6,.div 8 8 21 7,
  .mul 22 4704 4704 8,.mul 23 4702 4702 9,.add 3 22 23 10,.div 3 3 21 11,
  .sub 6 23 22 12,.div 6 6 21 13,
  .mul 22 4705 4705 14,.mul 23 4706 4706 15,.add 4 22 23 16,.div 4 4 21 17,
  .sub 7 23 22 18,.div 7 7 21 19,
  .copy 0 4700 20,.copy 1 4701 21,.copy 2 4702 22,.halt]

def thirdSquaredState (s : MachineState) : MachineState :=
  let r:=s.registers
  let f:=Function.update r 21 2
  let f:=Function.update f 22 (r 0*r 0)
  let f:=Function.update f 23 (r 1*r 1)
  let f:=Function.update f 5 ((r 0*r 0+r 1*r 1)/2)
  let f:=Function.update f 8 ((r 1*r 1-r 0*r 0)/2)
  {s with pc:=7,registers:=f}

def firstSquaredState (s : MachineState) : MachineState :=
  let r:=s.registers
  let f:=Function.update r 22 (r 4704*r 4704)
  let f:=Function.update f 23 (r 4702*r 4702)
  let f:=Function.update f 3 ((r 4704*r 4704+r 4702*r 4702)/r 21)
  let f:=Function.update f 6 ((r 4702*r 4702-r 4704*r 4704)/r 21)
  {s with pc:=13,registers:=f}

def secondSquaredState (s : MachineState) : MachineState :=
  let r:=s.registers
  let f:=Function.update r 22 (r 4705*r 4705)
  let f:=Function.update f 23 (r 4706*r 4706)
  let f:=Function.update f 4 ((r 4705*r 4705+r 4706*r 4706)/r 21)
  let f:=Function.update f 7 ((r 4706*r 4706-r 4705*r 4705)/r 21)
  {s with pc:=19,registers:=f}

def squareFinishedState (s : MachineState) : MachineState :=
  let r:=s.registers
  let f:=Function.update r 0 (r 4700)
  let f:=Function.update f 1 (r 4701)
  {s with pc:=22,registers:=Function.update f 2 (r 4702)}

def squarePreparationState (s : MachineState) : MachineState :=
  squareFinishedState (secondSquaredState (firstSquaredState (thirdSquaredState s)))

theorem preparation_lengths : realOffsetProgram.length=14 ∧
    imaginaryOffsetProgram.length=12 ∧ squarePreparationProgram.length=23 := by decide

set_option maxHeartbeats 4000000 in
theorem realOffsetProgram_execute (s : MachineState) (hpc : s.pc=0) :
    execute realOffsetProgram 13 s=some (realOffsetState s) ∧
      Halted realOffsetProgram (realOffsetState s) := by
  constructor
  · simp (config := {maxSteps:=1000000}) [execute,step,realOffsetProgram,realOffsetState,
      NLASmallAnnulusOffset.realOffsetState,hpc]
  · rfl

set_option maxHeartbeats 4000000 in
theorem imaginaryOffsetProgram_execute (s : MachineState) (hpc : s.pc=0) :
    execute imaginaryOffsetProgram 11 s=some (imaginaryOffsetState s) ∧
      Halted imaginaryOffsetProgram (imaginaryOffsetState s) := by
  constructor
  · simp (config := {maxSteps:=1000000}) [execute,step,imaginaryOffsetProgram,imaginaryOffsetState,
      NLASmallAnnulusOffset.imaginaryOffsetState,hpc]
  · rfl

theorem thirdSquared_execute (s : MachineState) (hpc : s.pc=0) :
    execute squarePreparationProgram 7 s=some (thirdSquaredState s) := by
  simp [execute,step,squarePreparationProgram,thirdSquaredState,hpc]

theorem firstSquared_execute (s : MachineState) (hpc : s.pc=7) (hDen : s.registers 21≠0) :
    execute squarePreparationProgram 6 s=some (firstSquaredState s) := by
  simp [execute,step,squarePreparationProgram,firstSquaredState,hpc,hDen]

theorem secondSquared_execute (s : MachineState) (hpc : s.pc=13) (hDen : s.registers 21≠0) :
    execute squarePreparationProgram 6 s=some (secondSquaredState s) := by
  simp [execute,step,squarePreparationProgram,secondSquaredState,hpc,hDen]

theorem squareFinished_execute (s : MachineState) (hpc : s.pc=19) :
    execute squarePreparationProgram 3 s=some (squareFinishedState s) := by
  simp [execute,step,squarePreparationProgram,squareFinishedState,hpc]

theorem squarePreparationProgram_execute (s : MachineState) (hpc : s.pc=0) :
    execute squarePreparationProgram 22 s=some (squarePreparationState s) ∧
      Halted squarePreparationProgram (squarePreparationState s) := by
  constructor
  · have ha:=thirdSquared_execute s hpc
    have hb:=firstSquared_execute (thirdSquaredState s) rfl (by simp [thirdSquaredState])
    have hc:=secondSquared_execute (firstSquaredState (thirdSquaredState s)) rfl
      (by simp [firstSquaredState,thirdSquaredState])
    have hd:=squareFinished_execute (secondSquaredState (firstSquaredState (thirdSquaredState s))) rfl
    change execute squarePreparationProgram (7+(6+(6+3))) s=some _
    rw [execute_add,ha,Option.bind_some,execute_add,hb,Option.bind_some,
      execute_add,hc,Option.bind_some,hd]
    rfl
  · rfl

theorem realOffsetState_values (m source arena B left right : ℕ) (s : MachineState)
    (h : Cache m source arena B left right s) :
    (realOffsetState s).indices 0=m ∧ (realOffsetState s).indices 15=source ∧
      (realOffsetState s).indices 17=arena ∧ (realOffsetState s).indices 197=B ∧
      (⟨(realOffsetState s).registers 0,(realOffsetState s).registers 1⟩ : ℂ)=
        (⟨s.registers 4600,s.registers 4601⟩ : ℂ)+((2*s.registers 1:ℝ):ℂ) ∧
      (realOffsetState s).registers 4700=s.registers 4600 ∧
      (realOffsetState s).registers 4701=s.registers 4601 ∧
      (realOffsetState s).registers 4702=s.registers 1 ∧
      (realOffsetState s).registers 4704=s.registers 0 := by
  simp [realOffsetState,NLASmallAnnulusOffset.realOffsetState,
    h.degree,h.sourceBase,h.arenaBase,h.precision,Complex.ext_iff]

theorem imaginaryOffsetState_values (m source arena B left right : ℕ) (s : MachineState)
    (h : Cache m source arena B left right s) :
    (imaginaryOffsetState s).indices 0=m ∧ (imaginaryOffsetState s).indices 15=source ∧
      (imaginaryOffsetState s).indices 17=arena ∧ (imaginaryOffsetState s).indices 197=B ∧
      (⟨(imaginaryOffsetState s).registers 0,(imaginaryOffsetState s).registers 1⟩ : ℂ)=
        (⟨s.registers 4700,s.registers 4701⟩ : ℂ)+Complex.I*((2*s.registers 4702:ℝ):ℂ) ∧
      (imaginaryOffsetState s).registers 4700=s.registers 4700 ∧
      (imaginaryOffsetState s).registers 4701=s.registers 4701 ∧
      (imaginaryOffsetState s).registers 4702=s.registers 4702 ∧
      (imaginaryOffsetState s).registers 4704=s.registers 4704 ∧
      (imaginaryOffsetState s).registers 4705=s.registers 0 ∧
      (imaginaryOffsetState s).registers 4706=s.registers 1 := by
  simp [imaginaryOffsetState,NLASmallAnnulusOffset.imaginaryOffsetState,
    h.degree,h.sourceBase,h.arenaBase,h.precision,Complex.ext_iff]

theorem squarePreparationState_values (s : MachineState) :
    (squarePreparationState s).registers 0=s.registers 4700 ∧
      (squarePreparationState s).registers 1=s.registers 4701 ∧
      (squarePreparationState s).registers 2=s.registers 4702 ∧
      (squarePreparationState s).registers 3=((s.registers 4704)^2+(s.registers 4702)^2)/2 ∧
      (squarePreparationState s).registers 4=((s.registers 4705)^2+(s.registers 4706)^2)/2 ∧
      (squarePreparationState s).registers 5=((s.registers 0)^2+(s.registers 1)^2)/2 ∧
      (squarePreparationState s).registers 6=((s.registers 4702)^2-(s.registers 4704)^2)/2 ∧
      (squarePreparationState s).registers 7=((s.registers 4706)^2-(s.registers 4705)^2)/2 ∧
      (squarePreparationState s).registers 8=((s.registers 1)^2-(s.registers 0)^2)/2 := by
  simp [squarePreparationState,squareFinishedState,secondSquaredState,firstSquaredState,thirdSquaredState,pow_two]

theorem preparation_memory_indices (s : MachineState) :
    (realOffsetState s).memory=s.memory ∧ (imaginaryOffsetState s).memory=s.memory ∧
      (squarePreparationState s).memory=s.memory ∧ (squarePreparationState s).indices=s.indices := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem realOffsetState_frames (s : MachineState) :
    (∀ i, i≠0 → i≠15 → i≠17 → i≠197 → i≠4804 →
      (realOffsetState s).indices i=s.indices i) ∧
      (∀ i, 2 ≤ i → (i<4700 ∨ 4705 ≤ i) → (realOffsetState s).registers i=s.registers i) := by
  constructor
  · intro i h0 h15 h17 h197 h4804
    simp [realOffsetState,NLASmallAnnulusOffset.realOffsetState,Function.update_of_ne,h0,h15,h17,h197,h4804]
  · intro i hi hOut
    have h0 : i≠0:=by omega
    have h1 : i≠1:=by omega
    have h4700 : i≠4700:=by omega
    have h4701 : i≠4701:=by omega
    have h4702 : i≠4702:=by omega
    have h4703 : i≠4703:=by omega
    have h4704 : i≠4704:=by omega
    simp [realOffsetState,NLASmallAnnulusOffset.realOffsetState,Function.update_of_ne,h0,h1,h4700,h4701,h4702,h4703,h4704]

theorem imaginaryOffsetState_frames (s : MachineState) :
    (∀ i, i≠0 → i≠15 → i≠17 → i≠197 → i≠4804 →
      (imaginaryOffsetState s).indices i=s.indices i) ∧
      (∀ i, 2 ≤ i → i≠4703 → i≠4705 → i≠4706 →
        (imaginaryOffsetState s).registers i=s.registers i) := by
  constructor
  · intro i h0 h15 h17 h197 h4804
    simp [imaginaryOffsetState,NLASmallAnnulusOffset.imaginaryOffsetState,Function.update_of_ne,h0,h15,h17,h197,h4804]
  · intro i hi h4703 h4705 h4706
    have h0 : i≠0:=by omega
    have h1 : i≠1:=by omega
    simp [imaginaryOffsetState,NLASmallAnnulusOffset.imaginaryOffsetState,Function.update_of_ne,h0,h1,h4703,h4705,h4706]

theorem squarePreparationState_frames (s : MachineState) (i : ℕ) (hi : 24 ≤ i) :
    (squarePreparationState s).registers i=s.registers i := by
  have h0 : i≠0:=by omega
  have h1 : i≠1:=by omega
  have h2 : i≠2:=by omega
  have h3 : i≠3:=by omega
  have h4 : i≠4:=by omega
  have h5 : i≠5:=by omega
  have h6 : i≠6:=by omega
  have h7 : i≠7:=by omega
  have h8 : i≠8:=by omega
  have h21 : i≠21:=by omega
  have h22 : i≠22:=by omega
  have h23 : i≠23:=by omega
  simp [squarePreparationState,squareFinishedState,secondSquaredState,firstSquaredState,thirdSquaredState,
    Function.update_of_ne,h0,h1,h2,h3,h4,h5,h6,h7,h8,h21,h22,h23]

end NLALargeAnnulusPreparation
end
