module

public import SpectralRegularisation.Implementation.PhaseNearestNodeAlgebraWork

@[expose] public section

/-! Actual complex division target for one node, in ordinary real words.
The coefficient and scale registers are above the nearest-program scratch. -/
noncomputable section
set_option autoImplicit false
namespace NLAPhaseNodeTarget
open DeterministicSpectralRegularisation NLAPhaseNearestNodeAlgebra

def targetProgram : Program := [
  .mul 23 27 27 1,.mul 25 28 28 2,.add 23 23 25 3,
  .mul 24 29 29 4,.mul 25 30 30 5,.add 24 24 25 6,
  .mul 25 27 29 7,.mul 26 28 30 8,.add 25 25 26 9,
  .div 25 25 24 10,.literal 26 1 11,.sub 25 25 26 12,
  .mul 20 31 25 13,.halt]

theorem targetProgram_length : targetProgram.length=14 := by decide

def squaredModulus (z : ℂ) : ℝ := z.re*z.re+z.im*z.im

theorem squaredModulus_positive (z : ℂ) (hz : z≠0) : 0<squaredModulus z := by
  by_contra h
  have hr : z.re=0 := by
    dsimp [squaredModulus] at h
    nlinarith [sq_nonneg z.re,sq_nonneg z.im]
  have hi : z.im=0 := by
    dsimp [squaredModulus] at h
    nlinarith [sq_nonneg z.re,sq_nonneg z.im]
  exact hz (Complex.ext hr hi)

def targetState (s : MachineState) (a b : ℂ) (D : ℝ) : MachineState :=
  let r0:=Function.update s.registers 23 (a.re*a.re)
  let r1:=Function.update r0 25 (a.im*a.im)
  let r2:=Function.update r1 23 (squaredModulus a)
  let r3:=Function.update r2 24 (b.re*b.re)
  let r4:=Function.update r3 25 (b.im*b.im)
  let r5:=Function.update r4 24 (squaredModulus b)
  let r6:=Function.update r5 25 (a.re*b.re)
  let r7:=Function.update r6 26 (a.im*b.im)
  let r8:=Function.update r7 25 (a.re*b.re+a.im*b.im)
  let r9:=Function.update r8 25 ((a.re*b.re+a.im*b.im)/squaredModulus b)
  let r10:=Function.update r9 26 1
  let r11:=Function.update r10 25 ((a.re*b.re+a.im*b.im)/squaredModulus b-1)
  {s with pc:=13,registers:=Function.update r11 20 (D*((a.re*b.re+a.im*b.im)/squaredModulus b-1))}

theorem target_execute (a b : ℂ) (D : ℝ) (s : MachineState)
    (hpc : s.pc=0) (haR : s.registers 27=a.re) (haI : s.registers 28=a.im)
    (hbR : s.registers 29=b.re) (hbI : s.registers 30=b.im)
    (hD : s.registers 31=D) (hb : b≠0) :
    execute targetProgram 13 s=some (targetState s a b D) := by
  have hden : squaredModulus b≠0 := ne_of_gt (squaredModulus_positive b hb)
  simp only [squaredModulus] at hden
  simp [execute,step,targetProgram,hpc,haR,haI,hbR,hbI,hD,targetState,squaredModulus,hden]

theorem targetProgram_correct (a b : ℂ) (D : ℝ) (s : MachineState)
    (hpc : s.pc=0) (haR : s.registers 27=a.re) (haI : s.registers 28=a.im)
    (hbR : s.registers 29=b.re) (hbI : s.registers 30=b.im)
    (hD : s.registers 31=D) (hb : b≠0) :
    ∃ final,execute targetProgram 13 s=some final ∧ Halted targetProgram final ∧
      final.pc=13 ∧ final.registers 20=nodeTarget D a b ∧
      final.registers 23=squaredModulus a ∧ final.registers 24=squaredModulus b ∧
      final.indices=s.indices ∧ final.memory=s.memory ∧
      (∀ r : ℕ, r≠20 → r≠23 → r≠24 → r≠25 → r≠26 → final.registers r=s.registers r) := by
  refine ⟨targetState s a b D,target_execute a b D s hpc haR haI hbR hbI hD hb,?_,rfl,?_,?_,?_,rfl,rfl,?_⟩
  · simp [Halted,targetProgram,targetState]
  · simp [targetState,nodeTarget,Complex.div_re,Complex.normSq_apply,squaredModulus,add_div]
  · simp [targetState]
  · simp [targetState]
  · intro r h20 h23 h24 h25 h26
    simp [targetState,Function.update_of_ne h20,Function.update_of_ne h23,
      Function.update_of_ne h24,Function.update_of_ne h25,Function.update_of_ne h26]

end NLAPhaseNodeTarget
