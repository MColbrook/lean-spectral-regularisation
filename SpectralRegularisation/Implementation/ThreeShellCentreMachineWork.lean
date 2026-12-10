module

/- Ordinary field computation of the three-shell centre and common-point
   radius. Inputs are real0/1=C,2=r,3/4/5=Rj,6/7/8=Deltaj. -/
public import SpectralRegularisation.Implementation.ThreeShellWidthWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAThreeShellCentreMachine
open DeterministicSpectralRegularisation NLAThreeShellGeometry

def centreProgram : Program := [
  .literal 13 4 1,.mul 14 2 2 2,.mul 15 13 14 3,.mul 16 13 2 4,
  .add 17 15 3 5,.sub 17 17 4 6,.div 17 17 16 7,.add 10 0 17 8,
  .add 18 15 3 9,.sub 18 18 5 10,.div 18 18 16 11,.add 11 1 18 12,
  .literal 19 2 13,.mul 19 19 6 14,.add 20 19 7 15,.add 20 20 8 16,
  .div 12 20 16 17,.halt]

def centreState (s : MachineState) : MachineState :=
  let R := s.registers
  let f := Function.update R 13 4
  let f := Function.update f 14 (R 2*R 2)
  let f := Function.update f 15 (4*(R 2*R 2))
  let f := Function.update f 16 (4*R 2)
  let f := Function.update f 17 ((4*(R 2*R 2)+R 3-R 4)/(4*R 2))
  let f := Function.update f 10 (R 0+(4*(R 2*R 2)+R 3-R 4)/(4*R 2))
  let f := Function.update f 18 ((4*(R 2*R 2)+R 3-R 5)/(4*R 2))
  let f := Function.update f 11 (R 1+(4*(R 2*R 2)+R 3-R 5)/(4*R 2))
  let f := Function.update f 19 (2*R 6)
  let f := Function.update f 20 (2*R 6+R 7+R 8)
  {s with pc:=17,registers:=Function.update f 12 ((2*R 6+R 7+R 8)/(4*R 2))}

def inputCentre (s : MachineState) : ℂ := ⟨s.registers 0,s.registers 1⟩
def outputCentre (s : MachineState) : ℂ := ⟨s.registers 10,s.registers 11⟩

theorem centreProgram_length : centreProgram.length=18 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem centreProgram_execute (s : MachineState) (hpc : s.pc=0) (hr : s.registers 2≠0) :
    execute centreProgram 17 s=some (centreState s) := by
  simp (config := {maxSteps := 1000000}) [execute,step,centreProgram,centreState,hpc,hr]

theorem centreState_values (s : MachineState) :
    outputCentre (centreState s)=centre (inputCentre s) (s.registers 2)
      (s.registers 3) (s.registers 4) (s.registers 5) ∧
      (centreState s).registers 12=radius (s.registers 2) (s.registers 6) (s.registers 7) (s.registers 8) := by
  constructor
  · apply Complex.ext <;>
      simp only [outputCentre,inputCentre,centre,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
    all_goals simp [centreState,pow_two]
  · simp [centreState,radius]

theorem centreState_frames (s : MachineState) :
    (centreState s).memory=s.memory ∧ (centreState s).indices=s.indices ∧
      (∀ i, i < 10 ∨ 21 ≤ i → (centreState s).registers i=s.registers i) := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi
  have h10 : i≠10 := by omega
  have h11 : i≠11 := by omega
  have h12 : i≠12 := by omega
  have h13 : i≠13 := by omega
  have h14 : i≠14 := by omega
  have h15 : i≠15 := by omega
  have h16 : i≠16 := by omega
  have h17 : i≠17 := by omega
  have h18 : i≠18 := by omega
  have h19 : i≠19 := by omega
  have h20 : i≠20 := by omega
  simp [centreState,Function.update_of_ne,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20]

theorem centreProgram_correct (s : MachineState) (hpc : s.pc=0) (hr : 0<s.registers 2) :
    ∃ final,execute centreProgram 17 s=some final ∧ Halted centreProgram final ∧ final.pc=17 ∧
      outputCentre final=centre (inputCentre s) (s.registers 2) (s.registers 3) (s.registers 4) (s.registers 5) ∧
      final.registers 12=radius (s.registers 2) (s.registers 6) (s.registers 7) (s.registers 8) ∧
      final.memory=s.memory ∧ final.indices=s.indices ∧
      (∀ i, i < 10 ∨ 21 ≤ i → final.registers i=s.registers i) := by
  exact ⟨centreState s,centreProgram_execute s hpc hr.ne',rfl,rfl,
    (centreState_values s).1,(centreState_values s).2,(centreState_frames s).1,
    (centreState_frames s).2.1,(centreState_frames s).2.2⟩

theorem centreProgram_in_caller (before after : Program) (stop : Instruction)
    (s : MachineState) (hpc : s.pc=before.length) (hr : 0<s.registers 2) :
    ∃ final,execute (embedProgram before centreProgram after stop) 17 s=some final ∧
      (embedProgram before centreProgram after stop)[final.pc]?=some stop ∧ final.pc=before.length+17 ∧
      outputCentre final=centre (inputCentre s) (s.registers 2) (s.registers 3) (s.registers 4) (s.registers 5) ∧
      final.registers 12=radius (s.registers 2) (s.registers 6) (s.registers 7) (s.registers 8) ∧
      final.memory=s.memory ∧ final.indices=s.indices ∧
      (∀ i, i < 10 ∨ 21 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨result,he,hh,hp,hY,hR,hm,hi,hFrame⟩ := centreProgram_correct {s with pc:=0} rfl hr
  have hStart : relocateState before.length {s with pc:=0}=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hCall := embedProgram_execute before centreProgram after stop 17 {s with pc:=0} result he
  rw [hStart] at hCall
  exact ⟨relocateState before.length result,hCall,embedProgram_halt_target before centreProgram after stop result hh,
    congrArg (before.length+·) hp,hY,hR,hm,hi,hFrame⟩

end NLAThreeShellCentreMachine
end
