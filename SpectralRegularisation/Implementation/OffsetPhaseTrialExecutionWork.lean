module

public import SpectralRegularisation.Implementation.OffsetPhaseTrialProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseOffsetTrialExecution
open DeterministicSpectralRegularisation NLAOffsetPhaseRows NLAPhaseFlagTrial
open NLAPhaseOffsetTrialProgram NLAPhaseFlagExecution NLAPhaseTrialAlgebra
open NLAScalarTrialSelector

theorem rowMemory_words (count out : ℕ) (a b : ℕ  →  ℂ) (memory : ℕ  →  ℝ)
    (h : ∀ i<count,∀ k<4,memory (out+4*i+k)=nodeWords (a i) (b i) k) (i : ℕ) (hi : i < count) :
    leftWord memory out i=a i ∧ rightWord memory out i=b i := by
  constructor
  · apply Complex.ext
    · simpa [leftWord,nodeWords] using h i hi 0 (by decide)
    · simpa [leftWord,nodeWords] using h i hi 1 (by decide)
  · apply Complex.ext
    · simpa [rightWord,nodeWords] using h i hi 2 (by decide)
    · simpa [rightWord,nodeWords] using h i hi 3 (by decide)

theorem evaluatedProgram_correct (M count pb qb out base : ℕ) (D r : ℝ) (z : ℂ)
    (hD : 1  ≤  D) (hSpacing : 2*(M:ℝ)  ≤  D) (hCount : count ≤ M)
    (hP : pb+2*count ≤ out) (hQ : qb+2*count ≤ out) (hBefore : out+4*count ≤ base)
    (s : MachineState) (hp : s.pc=0) (hc : s.indices 39000=count) (hM : s.indices 39001=M)
    (hpb : s.indices 39002=pb) (hqb : s.indices 39003=qb) (hb : s.indices 39004=base) (hOut : s.indices 39005=out)
    (hWord : s.registers 31=D) (hzR : s.registers 41=z.re) (hzI : s.registers 42=z.im)
    (hr : s.registers 43=r) :
    ∃ ticks f j,execute evaluatedProgram ticks s=some f ∧ Halted evaluatedProgram f ∧
      f.pc=169 ∧ ticks ≤ evaluatedClock M count ∧ f.indices 1=j ∧ j ≤ M ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=NLAPhaseTrialResult.trialValue z D j ∧
      (∀ i : ℕ, i < count  →  ‖valueWord s.memory pb i‖/(10*D) ≤ 
        ‖valueWord s.memory pb i-((r:ℂ)*(⟨f.registers 4,f.registers 5⟩:ℂ))*valueWord s.memory qb i‖) ∧
      (∀ x : ℕ, (x<out ∨ out+4*count ≤ x)  →  (x<base ∨ base+(M+1) ≤ x)  →  f.memory x=s.memory x) ∧
      (∀ i : ℕ, 39100  ≤  i  →  f.indices i=s.indices i) ∧
      (∀ v : ℕ, 44  ≤  v  →  f.registers v=s.registers v) := by
  obtain ⟨t,u,he,hh,hpu,ht,hrows,hm,hi,hre⟩:=
    rowsProgram_words_correct count pb qb out z r hP hQ s hp hc hpb hqb hOut hzR hzI hr
  have hc0:=embedProgram_execute [] rowsProgram
    (flagSetup++selectProgram.map (relocateInstruction 40 .halt)) rowReturn t s u he
  have hs0:=embedProgram_halt_target [] rowsProgram
    (flagSetup++selectProgram.map (relocateInstruction 40 .halt)) rowReturn u hh
  simp only [List.length_nil,relocateState,Nat.zero_add] at hc0 hs0
  rw [←as_rows_embed] at hc0 hs0
  let v : MachineState:={u with pc:=35,registers:=Function.update u.registers 0 (u.registers 0)}
  have hv : execute evaluatedProgram 1 u=some v := by simp [execute,step,hs0,rowReturn,v]
  let w:=flagReady v
  have hw : execute evaluatedProgram 5 v=some w := flagSetup_execute v rfl
  have hcache (i : ℕ) (hn : 8  ≤  i) (hne : i≠39010) : v.indices i=s.indices i := hi i hn hne
  have hwM : w.indices 37000=M := by
    simpa [w,flagReady,v] using (hi 39001 (by decide) (by decide)).trans hM
  have hwC : w.indices 37023=count := by
    simpa [w,flagReady,v] using (hi 39000 (by decide) (by decide)).trans hc
  have hwB : w.indices 37021=base := by
    simpa [w,flagReady,v] using (hi 39004 (by decide) (by decide)).trans hb
  have hwD : w.registers 31=D := by simpa [w,flagReady,v] using (hre 31 (by decide)).trans hWord
  have hwR : w.registers 41=z.re := by simpa [w,flagReady,v] using (hre 41 (by decide)).trans hzR
  have hwI : w.registers 42=z.im := by simpa [w,flagReady,v] using (hre 42 (by decide)).trans hzI
  obtain ⟨t1,f,j,he1,hstop,hpf,ht1,hj,hjM,hz,hpasses,hframe,hidx,hreal⟩:=
    selectProgram_words_in_caller beforeSelect [] .halt M count out base D z hD hSpacing hCount
      hBefore w (by simp [w,flagReady,beforeSelect_length]) hwM hwC (by simpa [w,flagReady,v] using (hi 39005 (by decide) (by decide)).trans hOut) hwB hwD hwR hwI
  change execute evaluatedProgram t1 w=some f at he1
  refine ⟨t+1+5+t1,f,j,?_,hstop,?_,?_,hj,hjM,hz,?_,?_,?_,?_⟩
  · rw [execute_add,execute_add,execute_add,hc0,Option.bind_some,hv,Option.bind_some,hw,Option.bind_some];exact he1
  · simpa only [beforeSelect_length] using hpf
  · unfold evaluatedClock;omega
  · intro i hci
    have hwords:=rowMemory_words count out (valueWord s.memory pb)
      (fun i=>((r:ℂ)*z)*valueWord s.memory qb i) u.memory hrows i hci
    have hbnd:=hpasses i hci
    change NLAScalarNodeAvoidance.trialThreshold D (leftWord u.memory out i) ≤ 
      ‖NLAScalarNodeAvoidance.trialValue D j (leftWord u.memory out i) (rightWord u.memory out i)‖ at hbnd
    rw [hwords.1,hwords.2,trial_with_multiplier] at hbnd
    simpa only [NLAScalarNodeAvoidance.trialThreshold,hz] using hbnd
  · intro x hx hxb
    exact (hframe x hxb).trans (hm x hx)
  · intro i hn
    rw [hidx i (by omega)]
    simp [w,flagReady,v,Function.update_of_ne (by omega : i≠37020),
      Function.update_of_ne (by omega : i≠37023),Function.update_of_ne (by omega : i≠37000),
      Function.update_of_ne (by omega : i≠37021),hi i (by omega) (by omega)]
  · intro x hx
    rw [hreal x (by omega)]
    simpa [w,flagReady,v,Function.update_of_ne (by omega : x≠0)] using hre x (by omega)

end NLAPhaseOffsetTrialExecution
