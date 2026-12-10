module

public import SpectralRegularisation.Implementation.VectorTightNormalizationProgramWork
public import SpectralRegularisation.Implementation.VectorNormalizationAlgebraWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorTightNormalizationState
open DeterministicSpectralRegularisation NLAVectorTightNormalizationProgram

def sumState (s : MachineState) : MachineState :=
  {s with
    pc := 5
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update s.indices 85002 0) 85000 (s.indices 59000))
      85001 (s.indices 59600)) 59001 (s.indices 59600)) 59002 1}

def refineState (s : MachineState) : MachineState :=
  {s with
    pc := 2
    indices := Function.update s.indices 84003 7
    registers := Function.update s.registers 0 (s.registers 64)}

def finalScaleState (s : MachineState) : MachineState :=
  {s with
    pc := 8
    indices := Function.update (Function.update (Function.update
      (Function.update s.indices 59000 (s.indices 85000)) 59600 (s.indices 85001))
      15 (s.indices 85001)) 16 (s.indices 85000)
    registers := Function.update (Function.update (Function.update s.registers 8
      (s.registers 1)⁻¹) 78 (s.registers 78/s.registers 1)) 9 0}

theorem sumSetup_execution (s : MachineState) :
    execute sumSetup 5 {s with pc:=0} = some (sumState s) ∧
    Halted sumSetup (sumState s) := by
  constructor <;> simp [execute,step,sumSetup,sumState,Halted]

theorem refineSetup_execution (s : MachineState) :
    execute refineSetup 2 {s with pc:=0} = some (refineState s) ∧
    Halted refineSetup (refineState s) := by
  constructor <;> simp [execute,step,refineSetup,refineState,Halted]

theorem finalScaleSetup_execution (s : MachineState) (hz : s.indices 85002 = 0)
    (hy : 0 < s.registers 1) :
    execute finalScaleSetup 8 {s with pc:=0} = some (finalScaleState s) ∧
    Halted finalScaleSetup (finalScaleState s) := by
  constructor <;>
    simp [execute,step,finalScaleSetup,finalScaleState,Halted,hz,ne_of_gt hy,one_div]

theorem tight_dyadic_window (count : ℕ) (x : ℝ)
    (hl : (64/81:ℝ) ≤ x) (hu : x ≤ 1) :
    0 < x ∧ x ≤ (4:ℝ)^(count+1) ∧ 1 ≤ (4:ℝ)^(count+1)*x := by
  have hp0 : 1 ≤ (4:ℝ)^count := one_le_pow₀ (by norm_num)
  have hp : 4 ≤ (4:ℝ)^(count+1) := by rw [pow_succ]; nlinarith
  refine ⟨by linarith,by linarith,?_⟩
  nlinarith

theorem reciprocal_squared_value (x y : ℝ) :
    x/(y⁻¹)^2 = x*y^2 := by
  rw [inv_pow,div_inv_eq_mul]

theorem seven_bit_window (x y : ℝ)
    (hn : 0 ≤ NLARootReciprocalSqrt.residual x y)
    (hu : NLARootReciprocalSqrt.residual x y ≤ (1/2:ℝ)^7) :
    (127/128:ℝ) ≤ x*y^2 ∧ x*y^2 ≤ 1 := by
  unfold NLARootReciprocalSqrt.residual at hn hu
  constructor <;> norm_num at * <;> linarith

theorem words_rescale (z : ℂ) (a b y : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) :
    (z/((a*b:ℝ):ℂ))/((y⁻¹:ℝ):ℂ) = z/((a*(b/y):ℝ):ℂ) := by
  have hca : (a:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ha
  have hcb : (b:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hb
  have hcy : (y:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hy
  push_cast
  field_simp

end NLAVectorTightNormalizationState
end
