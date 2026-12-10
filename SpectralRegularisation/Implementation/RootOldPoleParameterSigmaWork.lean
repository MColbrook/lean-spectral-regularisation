module

public import SpectralRegularisation.Implementation.RootOldPoleParameterExecutionWork
public import SpectralRegularisation.Implementation.RootOldPoleSigmaProgramWork
public import SpectralRegularisation.Implementation.RootRealDyadicCountMathWork

@[expose] public section

/-! One fixed program computes paper G0 and the circle power, then selects
the exact sigma. The input contains only raw n0, delta90000 and radius106120;
no G0/power/minimum, successful trace or time certificate is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleParameterSigma
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootOldPoleParameterExecution NLARootOldPoleSigmaProgram NLARootOldPoleDiscriminant

def sources : List Program := [parameterProgram,sigmaProgram]

def size : ℕ := (sources.map List.length).sum

def parameterSigmaProgram : Program := chainCode sources 0 size ++ [.halt]

structure Result (initial final : MachineState) : Prop where
  dimension : final.indices 0=initial.indices 0
  cached_dimension : final.indices 106000=initial.indices 0
  lower_bound : final.registers 106121=paperG0 initial
  circle_power : final.registers 106122=(8:ℝ)^(initial.indices 0*(initial.indices 0-1))
  sigma : final.registers 106134=starterScale (initial.indices 0) (initial.registers 106120) (paperG0 initial)
  alpha : final.registers 106102=initial.registers 106102
  beta : final.registers 106103=initial.registers 106103
  radius : final.registers 106120=initial.registers 106120
  memory : final.memory=initial.memory
  indices : ∀ i,5 ≤ i → (i < 106000 ∨ 107000 ≤ i) → final.indices i=initial.indices i
  reals : ∀ i,6 ≤ i → (i < 106000 ∨ 107000 ≤ i) → final.registers i=initial.registers i

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted parameterSigmaProgram s := by
  have h := instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,parameterSigmaProgram,hp,size] using h

theorem parameterSigmaProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hn : 1 ≤ initial.indices 0) :
    ∃ ticks final,execute parameterSigmaProgram ticks initial=some final ∧
      Halted parameterSigmaProgram final ∧ final.pc=size ∧ Result initial final ∧
      ticks ≤ clock (initial.indices 0)+14 := by
  obtain ⟨t,middle,he,hh,hpc,h,ht⟩ := parameterProgram_correct {initial with pc:=0} rfl hn
  have hRadius : middle.registers 106120=initial.registers 106120 :=
    h.reals 106120 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hPow : middle.registers 106122=(8:ℝ)^(middle.indices 106000*(middle.indices 106000-1)) := by
    rw [h.cached_dimension]
    exact h.circle_power
  have hScale := sigmaProgram_correct {middle with pc:=0} rfl
    (by rw [h.cached_dimension];exact hn) h.circle_power_positive
  let done := computed {middle with pc:=0}
  have hFrame := computed_frame {middle with pc:=0}
  have hTrace : ChainExecution sources initial (t+1+(12+1+0)) done :=
    .cons _ _ initial middle done t _ he hh
      (.cons _ _ middle done done 12 0 hScale.1 hScale.2 (.nil done))
  have hRun := NLARootChargedChainEndpoint.chain_executes sources size
    (by change (_::_)≠[];intro q;cases q) initial done _ hp hTrace
  let final : MachineState := {done with pc:=size}
  have hResult : Result initial final := by
    refine ⟨h.dimension,h.cached_dimension,?_,?_,?_,?_,?_,?_,h.memory,?_,?_⟩
    · exact hFrame.2.2.2.1.trans h.lower_bound
    · exact hFrame.2.2.2.2.1.trans h.circle_power
    · change (computed {middle with pc:=0}).registers 106134=_
      rw [computed_sigma {middle with pc:=0} hPow,h.cached_dimension,hRadius,h.lower_bound]
      rfl
    · exact (hFrame.2.2.2.2.2 106102 (Or.inl (by decide))).trans
        (h.reals 106102 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact (hFrame.2.2.2.2.2 106103 (Or.inl (by decide))).trans
        (h.reals 106103 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact hFrame.2.2.1.trans hRadius
    · intro i hi hOutside
      exact h.indices i hi hOutside
    · intro i hi hOutside
      exact (hFrame.2.2.2.2.2 i (by omega)).trans
        (h.reals i hi (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have htRaw : t ≤ clock (initial.indices 0) := ht
  exact ⟨_,final,hRun,program_halted final rfl,rfl,hResult,by omega⟩

theorem parameter_exponent_log_bound (n : ℕ) (hn : 1 ≤ n) :
    Nat.clog 2 (n*(n-1)+1) ≤ 2*n := by
  have hSub : n-1+1=n := Nat.sub_add_cancel hn
  have hMul : n*(n-1)+n=n*n := by
    simpa only [Nat.mul_add,Nat.mul_one] using congrArg (fun k : ℕ => n*k) hSub
  have hCount : n*(n-1)+1 ≤ n*n := by nlinarith only [hMul,hn]
  have hReal := NLARootRealDyadicCount.nat_le_two_pow n
  have hNat : n ≤ 2^n := by exact_mod_cast hReal
  have hSquare := Nat.mul_self_le_mul_self hNat
  have hPower : n*n ≤ (2:ℕ)^(2*n) := by
    rw [show 2*n=n+n by omega,pow_add]
    exact hSquare
  exact Nat.clog_le_of_le_pow (hCount.trans hPower)

theorem parameter_clock_quadratic (n : ℕ) (hn : 1 ≤ n) : clock n+14 ≤ 128*(n+1)^2 := by
  have hLog := parameter_exponent_log_bound n hn
  unfold clock
  nlinarith only [hLog,hn]

theorem Result.sigma_positive {initial final : MachineState} (h : Result initial final)
    (hn : 1 ≤ initial.indices 0) (hd : 0 < initial.registers 90000)
    (hh : 0 < initial.registers 106120) : 0 < final.registers 106134 := by
  have hN : (0:ℝ) < (initial.indices 0:ℝ) := by
    exact_mod_cast (show 0 < initial.indices 0 by omega)
  have hG : 0 < paperG0 initial := by unfold paperG0;positivity
  rw [h.sigma]
  exact starter_scale_positive _ hn _ _ hh hG

end NLARootOldPoleParameterSigma
end
