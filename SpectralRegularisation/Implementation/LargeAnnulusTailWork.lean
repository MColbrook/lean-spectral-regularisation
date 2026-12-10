module

public import SpectralRegularisation.Implementation.LargeAnnulusQueryCallWork

@[expose] public section

/-! Actual final arithmetic after three executed shell queries. Every
midpoint is computed from cached endpoint words. The exact centre routine
is reused from ThreeShellCentreMachineWork; its smaller radius is replaced
by the charged conservative radius r0/100 used by the mass proof. No
midpoint, disk centre, result state or execution trace is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusTail
open DeterministicSpectralRegularisation NLALargeAnnulusIterationProgram
  NLALargeAnnulusPreparation NLAThreeShellCentreMachine

def computedCentre (s : MachineState) : ℂ :=
  NLAThreeShellGeometry.centre (⟨s.registers 4700,s.registers 4701⟩ : ℂ) (s.registers 4702)
    (((s.registers 4704)^2+(s.registers 4702)^2)/2)
    (((s.registers 4705)^2+(s.registers 4706)^2)/2)
    (((s.registers 0)^2+(s.registers 1)^2)/2)

def afterSquare (radix : ℕ) (s : MachineState) : MachineState :=
  returned radix 5 (squarePreparationState {s with pc:=0})

def afterCentre (radix : ℕ) (s : MachineState) : MachineState :=
  returned radix 6 (centreState {afterSquare radix s with pc:=0})

def afterRadius (radix : ℕ) (s : MachineState) : MachineState :=
  returned radix 7 (coarseRadiusState {afterCentre radix s with pc:=0})

theorem afterSquare_pc (radix : ℕ) (s : MachineState) :
    (afterSquare radix s).pc=address radix 6 := returned_sequential radix 5 (by decide) _

theorem afterCentre_pc (radix : ℕ) (s : MachineState) :
    (afterCentre radix s).pc=address radix 7 := returned_sequential radix 6 (by decide) _

theorem afterRadius_pc (radix : ℕ) (s : MachineState) :
    (afterRadius radix s).pc=address radix 8 := returned_sequential radix 7 (by decide) _

theorem afterSquare_values (radix : ℕ) (s : MachineState) :
    (afterSquare radix s).registers 0=s.registers 4700 ∧
      (afterSquare radix s).registers 1=s.registers 4701 ∧
      (afterSquare radix s).registers 2=s.registers 4702 ∧
      (afterSquare radix s).registers 3=((s.registers 4704)^2+(s.registers 4702)^2)/2 ∧
      (afterSquare radix s).registers 4=((s.registers 4705)^2+(s.registers 4706)^2)/2 ∧
      (afterSquare radix s).registers 5=((s.registers 0)^2+(s.registers 1)^2)/2 := by
  have h:=squarePreparationState_values {s with pc:=0}
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩

theorem afterSquare_frames (radix : ℕ) (s : MachineState) :
    (afterSquare radix s).memory=s.memory ∧ (afterSquare radix s).indices=s.indices ∧
      (∀ i, 24 ≤ i → (afterSquare radix s).registers i=s.registers i) := by
  exact ⟨rfl,rfl,fun i hi => squarePreparationState_frames {s with pc:=0} i hi⟩

theorem afterCentre_value (radix : ℕ) (s : MachineState) :
    outputCentre (afterCentre radix s)=computedCentre s := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩:=afterSquare_values radix s
  have hY:=(centreState_values {afterSquare radix s with pc:=0}).1
  change outputCentre (afterCentre radix s)=NLAThreeShellGeometry.centre
    (⟨(afterSquare radix s).registers 0,(afterSquare radix s).registers 1⟩ : ℂ)
    ((afterSquare radix s).registers 2) ((afterSquare radix s).registers 3)
    ((afterSquare radix s).registers 4) ((afterSquare radix s).registers 5) at hY
  rw [h0,h1,h2,h3,h4,h5] at hY
  exact hY

theorem afterCentre_frames (radix : ℕ) (s : MachineState) :
    (afterCentre radix s).memory=s.memory ∧ (afterCentre radix s).indices=s.indices ∧
      (∀ i, 24 ≤ i → (afterCentre radix s).registers i=s.registers i) := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi
  exact ((centreState_frames {afterSquare radix s with pc:=0}).2.2 i (Or.inr (by omega))).trans
    ((afterSquare_frames radix s).2.2 i hi)

theorem afterRadius_values (radix : ℕ) (s : MachineState) :
    outputCentre (afterRadius radix s)=computedCentre s ∧
      (afterRadius radix s).registers 12=s.registers 4702/100 := by
  have h:=coarseRadius_values {afterCentre radix s with pc:=0}
  constructor
  · change (⟨(afterRadius radix s).registers 10,(afterRadius radix s).registers 11⟩ : ℂ)=_
    change (afterRadius radix s).registers 12=(afterCentre radix s).registers 4702/100 ∧
      (afterRadius radix s).registers 10=(afterCentre radix s).registers 10 ∧
      (afterRadius radix s).registers 11=(afterCentre radix s).registers 11 ∧ _ at h
    rw [h.2.1,h.2.2.1]
    exact afterCentre_value radix s
  · calc
      _ = (afterCentre radix s).registers 4702/100 := h.1
      _ = _ := congrArg (fun x : ℝ => x/100) ((afterCentre_frames radix s).2.2 4702 (by decide))

theorem afterRadius_frames (radix : ℕ) (s : MachineState) :
    (afterRadius radix s).memory=s.memory ∧ (afterRadius radix s).indices=s.indices ∧
      (∀ i, 24 ≤ i → (afterRadius radix s).registers i=s.registers i) := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi
  exact (coarseRadius_frames {afterCentre radix s with pc:=0} i (by omega) (by omega)).trans
    ((afterCentre_frames radix s).2.2 i hi)

theorem tail_execute (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 5)
    (hr : 0<s.registers 4702) :
    execute (iterationProgram radix) 44 s=some (afterRadius radix s) := by
  obtain ⟨hSquare,hSquareHalt⟩:=squarePreparationProgram_execute {s with pc:=0} rfl
  have hA : execute (iterationProgram radix) 23 s=some (afterSquare radix s) :=
    execute_call radix 5 squarePreparationProgram (by decide) rfl s _ hpc 22 hSquare hSquareHalt
  have hPos : 0<(afterSquare radix s).registers 2 := by
    rw [(afterSquare_values radix s).2.2.1]
    exact hr
  have hCentre:=centreProgram_execute {afterSquare radix s with pc:=0} rfl hPos.ne'
  have hCentreHalt : Halted centreProgram (centreState {afterSquare radix s with pc:=0}) := rfl
  have hB : execute (iterationProgram radix) 18 (afterSquare radix s)=some (afterCentre radix s) :=
    execute_call radix 6 centreProgram (by decide) rfl (afterSquare radix s) _
      (afterSquare_pc radix s) 17 hCentre hCentreHalt
  obtain ⟨hRadius,hRadiusHalt⟩:=coarseRadius_execute {afterCentre radix s with pc:=0} rfl
  have hC : execute (iterationProgram radix) 3 (afterCentre radix s)=some (afterRadius radix s) :=
    execute_call radix 7 coarseRadiusProgram (by decide) rfl (afterCentre radix s) _
      (afterCentre_pc radix s) 2 hRadius hRadiusHalt
  change execute (iterationProgram radix) (23+(18+3)) s=some _
  rw [execute_add,hA,Option.bind_some,execute_add,hB,Option.bind_some]
  exact hC

theorem tail_correct (radix : ℕ) (s : MachineState) (hpc : s.pc=address radix 5)
    (hr : 0<s.registers 4702) :
    ∃ final, execute (iterationProgram radix) 44 s=some final ∧
      Halted (iterationProgram radix) final ∧ final.pc=address radix 8 ∧
      outputCentre final=computedCentre s ∧ final.registers 12=s.registers 4702/100 ∧
      final.memory=s.memory ∧ final.indices=s.indices ∧
      (∀ i, 24 ≤ i → final.registers i=s.registers i) := by
  exact ⟨afterRadius radix s,tail_execute radix s hpc hr,
    program_halted radix _ (afterRadius_pc radix s),afterRadius_pc radix s,
    (afterRadius_values radix s).1,(afterRadius_values radix s).2,
    (afterRadius_frames radix s).1,(afterRadius_frames radix s).2.1,(afterRadius_frames radix s).2.2⟩

end NLALargeAnnulusTail
end
