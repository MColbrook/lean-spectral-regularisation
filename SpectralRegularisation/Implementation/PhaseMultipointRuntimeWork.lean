module

public import SpectralRegularisation.Implementation.PhaseMultipointWordsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseMultipointRuntime
open DeterministicSpectralRegularisation NLAPhaseMultipointProgram NLAPhaseMultipointExecution NLAPhaseMultipointWords
open NLAPolynomialClientRuntime

def clockConstant (power : ℕ) : ℝ := NLAPolynomialMultipointRuntime.clockConstant power+37

theorem clockConstant_positive (power : ℕ) : 0<clockConstant power := by
  have h:=NLAPolynomialMultipointRuntime.clockConstant_positive power
  unfold clockConstant
  linarith

theorem phaseClock_bound (power N : ℕ) (hPower : 0<power) :
    (phaseClock (2^power) N:ℝ)≤clockConstant power*
      ((Nat.clog 2 (N+sampleCount N+2):ℝ)+4)^2*(N+sampleCount N+2:ℕ)^exponent power := by
  let S:=N+sampleCount N+2
  let F : ℝ:=(Nat.clog 2 S:ℝ)+4
  let Q : ℝ:=(S:ℝ)^exponent power
  have hs : 1≤S := by dsimp [S];omega
  have hMP : (NLAPolynomialMultipointExecution.multipointClock (2^power) N (sampleCount N):ℝ)≤
      NLAPolynomialMultipointRuntime.clockConstant power*F^2*Q :=
    NLAPolynomialMultipointRuntime.multipointClock_bound power N (sampleCount N) hPower
  have hQ : 0≤Q := by dsimp [Q];positivity
  have hNatural : (S:ℝ)≤Q := natural_le_power power S hs
  have hF : 1≤F^2 := by
    dsimp [F]
    nlinarith [show (0:ℝ)≤(Nat.clog 2 S:ℝ) from Nat.cast_nonneg _]
  have hScale : (S:ℝ)≤F^2*Q := hNatural.trans (by nlinarith only [hF,hQ])
  have hNat : 88*(mesh N+1)+12*sampleCount N+83≤37*S := by dsimp [S,sampleCount,mesh];omega
  have hOver : ((88*(mesh N+1)+12*sampleCount N+83:ℕ):ℝ)≤37*(S:ℝ) := by exact_mod_cast hNat
  have hOver' : ((88*(mesh N+1)+12*sampleCount N+83:ℕ):ℝ)≤37*(F^2*Q) :=
    hOver.trans (mul_le_mul_of_nonneg_left hScale (by norm_num))
  have hClock : (phaseClock (2^power) N:ℝ)=
      (NLAPolynomialMultipointExecution.multipointClock (2^power) N (sampleCount N):ℝ)+
      ((88*(mesh N+1)+12*sampleCount N+83:ℕ):ℝ) := by simp only [phaseClock,Nat.cast_add];ring
  change (phaseClock (2^power) N:ℝ)≤(NLAPolynomialMultipointRuntime.clockConstant power+37)*F^2*Q
  rw [hClock]
  nlinarith only [hMP,hOver']

theorem phaseProgram_words_in_caller_cost (before after : Program) (stop : Instruction)
    (power N psrc B : ℕ) (hPower : 0<power) (hN : 0<N) (radius : ℝ) (hRadius : 0<radius)
    (hBefore : psrc+2*N≤B) (s : MachineState) (hp : s.pc=before.length)
    (hCount : s.indices 0=N) (hP : s.indices 15=psrc) (hB : s.indices 17=B)
    (hWord : s.registers 40=radius) :
    ∃ ticks f j,execute (embedProgram before (phaseProgram (2^power)) after stop) ticks s=some f ∧
      (embedProgram before (phaseProgram (2^power)) after stop)[f.pc]?=some stop ∧
      f.pc=before.length+(address (2^power) 8+6) ∧
      (ticks:ℝ)≤clockConstant power*((Nat.clog 2 (N+sampleCount N+2):ℝ)+4)^2*
        (N+sampleCount N+2:ℕ)^exponent power ∧
      j<sampleCount N ∧ f.indices 1=j ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=NLACayleyGridMachine.flatSample (mesh N) radius j ∧
      ‖(⟨f.registers 4,f.registers 5⟩:ℂ)‖=radius ∧
      (49/50:ℝ)*sSup ((fun z : ℂ=>‖(coefficientPolynomial s.memory psrc N).eval z‖) '' Metric.sphere 0 radius)≤
        ‖(coefficientPolynomial s.memory psrc N).eval (⟨f.registers 4,f.registers 5⟩:ℂ)‖ ∧
      (∀ z : ℕ, z<B ∨ phaseEnd (2^power) N B≤z → f.memory z=s.memory z) ∧
      (∀ i : ℕ, 38100 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 41 ≤ r → f.registers r=s.registers r) := by
  have hk : 2≤(2:ℕ)^power := by
    have h:=Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) (show 1≤power by omega)
    simpa only [pow_one] using h
  obtain ⟨t,f,j,he,hs,hpf,ht,hj,hfj,hz,hnorm,hnear,hframe,hidx,hreal⟩:=
    phaseProgram_words_in_caller before after stop (2^power) N psrc B hk hN radius hRadius hBefore s hp hCount hP hB hWord
  refine ⟨t,f,j,he,hs,hpf,?_,hj,hfj,hz,hnorm,hnear,hframe,hidx,hreal⟩
  exact (by exact_mod_cast ht : (t:ℝ)≤phaseClock (2^power) N).trans (phaseClock_bound power N hPower)

end NLAPhaseMultipointRuntime
