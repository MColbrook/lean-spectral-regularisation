module

public import SpectralRegularisation.Implementation.RootOldPoleParameterCodeWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! Actual paper G0 and the discriminant-circle power, using two executions
of the attributed ordinary integer-power kernel. The input exponent, both
bases, G0 and both successful traces are constructed internally from raw
Nat0 and REAL90000. The original dimension is restored by executed code. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleParameterExecution
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootOldPoleParameterCode

def sources : List Program := [setupProgram,NLAScalarIntegerPower.powerProgram,
  bridgeProgram,NLAScalarIntegerPower.powerProgram,finishProgram]

def size : ℕ := (sources.map List.length).sum

def parameterProgram : Program := chainCode sources 0 size ++ [.halt]

def clock (n : ℕ) : ℕ := 26*Nat.clog 2 (n*(n-1)+1)+42

def paperG0 (s : MachineState) : ℝ :=
  (s.registers 90000/(8*(s.indices 0:ℝ)))^(s.indices 0*(s.indices 0-1))/16

structure Result (initial final : MachineState) : Prop where
  dimension : final.indices 0=initial.indices 0
  cached_dimension : final.indices 106000=initial.indices 0
  cached_exponent : final.indices 106010=initial.indices 0*(initial.indices 0-1)
  zero : final.indices 106090=0
  lower_bound : final.registers 106121=paperG0 initial
  circle_power : final.registers 106122=(8:ℝ)^(initial.indices 0*(initial.indices 0-1))
  memory : final.memory=initial.memory
  indices : ∀ i,5 ≤ i → (i < 106000 ∨ 107000 ≤ i) → final.indices i=initial.indices i
  reals : ∀ i,6 ≤ i → i≠106111 → i≠106121 → i≠106122 → i≠106140 → i≠106141 → i≠106142 →
    final.registers i=initial.registers i

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted parameterProgram s := by
  have h := instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,parameterProgram,hp,size] using h

theorem parameterProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hn : 1 ≤ initial.indices 0) :
    ∃ ticks final,execute parameterProgram ticks initial=some final ∧
      Halted parameterProgram final ∧ final.pc=size ∧ Result initial final ∧
      ticks ≤ clock (initial.indices 0) := by
  let n := initial.indices 0
  let d := n*(n-1)
  let ready := loaded {initial with pc:=0}
  have hSetup := setup_correct {initial with pc:=0} rfl hn
  obtain ⟨hN,hZero,hD,hExponent,hBase⟩ := loaded_values {initial with pc:=0}
  obtain ⟨t1,first,he1,hh1,hpc1,ht1,hv1,hq1,hf1,hr01,hr11,hm1,hi1,hr1⟩ :=
    NLAScalarIntegerPower.powerProgram_correct d {ready with pc:=0} rfl hExponent
  have hFirstN : first.indices 106000=n := (hi1 106000 (by decide)).trans hN
  have hFirstZero : first.indices 106090=0 := (hi1 106090 (by decide)).trans hZero
  have hFirstD : first.indices 106010=d := (hi1 106010 (by decide)).trans hD
  let middle := bridged {first with pc:=0}
  have hBridge := bridge_correct {first with pc:=0} rfl
  obtain ⟨hG0,hNextExponent,hEight⟩ := bridged_values {first with pc:=0}
  have hNext : middle.registers 0=(d:ℝ) :=
    hNextExponent.trans (congrArg (fun k : ℕ => (k:ℝ)) hFirstD)
  have hMiddleG0 : middle.registers 106121=paperG0 initial := by
    rw [hG0,hv1,hBase]
    rfl
  obtain ⟨t2,second,he2,hh2,hpc2,ht2,hv2,hq2,hf2,hr02,hr12,hm2,hi2,hr2⟩ :=
    NLAScalarIntegerPower.powerProgram_correct d {middle with pc:=0} rfl hNext
  have hSecondN : second.indices 106000=n := (hi2 106000 (by decide)).trans hFirstN
  have hSecondZero : second.indices 106090=0 := (hi2 106090 (by decide)).trans hFirstZero
  have hSecondD : second.indices 106010=d := (hi2 106010 (by decide)).trans hFirstD
  have hSecondEight : second.registers 4=(8:ℝ)^d := by rw [hv2,hEight]
  have hSecondG0 : second.registers 106121=paperG0 initial :=
    (hr2 106121 (by decide)).trans hMiddleG0
  let done := finished {second with pc:=0}
  have hFinish := finish_correct {second with pc:=0} rfl
  have hTrace : ChainExecution sources initial
      (10+1+(t1+1+(5+1+(t2+1+(2+1+0))))) done :=
    .cons _ _ initial ready done 10 _ hSetup.1 hSetup.2
      (.cons _ _ ready first done t1 _ he1 hh1
        (.cons _ _ first middle done 5 _ hBridge.1 hBridge.2
          (.cons _ _ middle second done t2 _ he2 hh2
            (.cons _ _ second done done 2 0 hFinish.1 hFinish.2 (.nil done)))))
  have hRun := NLARootChargedChainEndpoint.chain_executes sources size
    (by change (_::_)≠[];intro h;cases h) initial done _ hp hTrace
  let final : MachineState := {done with pc:=size}
  have hResult : Result initial final := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · change second.indices 106000+second.indices 106090=initial.indices 0
      rw [hSecondN,hSecondZero,Nat.add_zero]
    · exact ((finished_frame {second with pc:=0}).2.1 106000 (by decide)).trans hSecondN
    · exact ((finished_frame {second with pc:=0}).2.1 106010 (by decide)).trans hSecondD
    · exact ((finished_frame {second with pc:=0}).2.1 106090 (by decide)).trans hSecondZero
    · exact ((finished_frame {second with pc:=0}).2.2 106121 (by decide)).trans hSecondG0
    · exact (finished_values {second with pc:=0}).1.trans hSecondEight
    · exact hm2.trans hm1
    · intro i hi hOutside
      exact ((finished_frame {second with pc:=0}).2.1 i (by omega)).trans
        ((hi2 i hi).trans ((hi1 i hi).trans ((loaded_frame {initial with pc:=0}).2.1 i hOutside)))
    · intro i hi h111 h121 h122 h140 h141 h142
      exact ((finished_frame {second with pc:=0}).2.2 i h122).trans
        ((hr2 i (by omega)).trans
          (((bridged_frame {first with pc:=0}).2.2 i hi h121 h142).trans
            ((hr1 i (by omega)).trans ((loaded_frame {initial with pc:=0}).2.2 i hi h111 h140 h141))))
  refine ⟨_,final,hRun,program_halted final rfl,rfl,hResult,?_⟩
  dsimp only [clock]
  change _ ≤ 26*Nat.clog 2 (d+1)+42
  omega

theorem Result.circle_power_positive {initial final : MachineState} (h : Result initial final) :
    0 < final.registers 106122 := by rw [h.circle_power];positivity

theorem Result.lower_bound_positive {initial final : MachineState} (h : Result initial final)
    (hn : 1 ≤ initial.indices 0) (hd : 0 < initial.registers 90000) :
    0 < final.registers 106121 := by
  have hN : (0:ℝ) < (initial.indices 0:ℝ) := by
    exact_mod_cast (show 0 < initial.indices 0 by omega)
  rw [h.lower_bound]
  unfold paperG0
  positivity

end NLARootOldPoleParameterExecution
end
