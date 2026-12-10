module

public import SpectralRegularisation.Implementation.RootOldPoleFrobeniusWork

@[expose] public section

/-! The actual eight ordinary instructions computing the two field scales.
The Frobenius scans will supply the two nonnegative squared sums. This
small producer changes no memory or natural register and has a full real
register frame. There is no square-root, reciprocal or norm opcode. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleFieldScaleProgram
open DeterministicSpectralRegularisation NLARootOldPoleFrobenius

def fieldScaleProgram : Program := [
  .literal 106110 1 1,.indexToReal 106111 106000 2,
  .add 106112 106110 106100 3,.mul 106112 106111 106112 4,
  .div 106102 106110 106112 5,
  .add 106113 106110 106101 6,.mul 106113 106111 106113 7,
  .div 106103 106110 106113 8,.halt]

def computed (s : MachineState) : MachineState :=
  let x := (s.indices 106000:ℝ)*(1+s.registers 106100)
  let y := (s.indices 106000:ℝ)*(1+s.registers 106101)
  {s with
    pc := 8
    registers := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.registers 106110 1)
      106111 (s.indices 106000:ℝ)) 106112 x) 106102 (1/x))
      106113 y) 106103 (1/y)}

def changedReals : Finset ℕ := {106110,106111,106112,106102,106113,106103}

theorem fieldScaleProgram_length : fieldScaleProgram.length=9 := rfl

theorem fieldScaleProgram_correct (s : MachineState) (hp : s.pc=0)
    (hn : 1 ≤ s.indices 106000) (hx : 0 ≤ s.registers 106100)
    (hy : 0 ≤ s.registers 106101) :
    execute fieldScaleProgram 8 s=some (computed s) ∧
      Halted fieldScaleProgram (computed s) := by
  have hN : (0:ℝ) < (s.indices 106000:ℝ) := by
    exact_mod_cast (show 0 < s.indices 106000 by omega)
  have hX : (s.indices 106000:ℝ)*(1+s.registers 106100)≠0 :=
    ne_of_gt (mul_pos hN (by linarith only [hx]))
  have hY : (s.indices 106000:ℝ)*(1+s.registers 106101)≠0 :=
    ne_of_gt (mul_pos hN (by linarith only [hy]))
  constructor
  · simp [execute,step,fieldScaleProgram,hp,computed,hX,hY]
  · rfl

theorem computed_scales (s : MachineState) :
    (computed s).registers 106102=((s.indices 106000:ℝ)*(1+s.registers 106100))⁻¹ ∧
      (computed s).registers 106103=((s.indices 106000:ℝ)*(1+s.registers 106101))⁻¹ := by
  simp [computed,one_div]

theorem computed_frame (s : MachineState) :
    (computed s).memory=s.memory ∧ (computed s).indices=s.indices ∧
      ∀ i,i∉changedReals → (computed s).registers i=s.registers i := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi
  simp only [changedReals,Finset.mem_insert,Finset.mem_singleton,not_or] at hi
  simp only [computed,Function.update_of_ne hi.1,
    Function.update_of_ne hi.2.1,Function.update_of_ne hi.2.2.1,
    Function.update_of_ne hi.2.2.2.1,Function.update_of_ne hi.2.2.2.2.1,
    Function.update_of_ne hi.2.2.2.2.2]

theorem computed_physical_scales {n : ℕ} (X Y : CMatrix n) (s : MachineState)
    (hn : s.indices 106000=n) (hx : s.registers 106100=frobeniusSquared X)
    (hy : s.registers 106101=frobeniusSquared Y) :
    (computed s).registers 106102=fieldScale X ∧
      (computed s).registers 106103=fieldScale Y := by
  simpa only [hn,hx,hy,fieldScale] using computed_scales s

end NLARootOldPoleFieldScaleProgram
end
