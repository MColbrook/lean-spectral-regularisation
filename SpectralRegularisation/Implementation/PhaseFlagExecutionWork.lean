module

public import SpectralRegularisation.Implementation.PhaseFlagLoopWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseFlagExecution
open DeterministicSpectralRegularisation NLAPhaseFlagProgram NLAPhaseFlagPreparation
open NLAPhaseFlagInvariant NLAPhaseFlagLoop NLAPhaseExclusionFlags NLAPhaseFlagScanCaller
open NLAScalarNodeAvoidance

def phaseClock (M count : ℕ) : ℕ := count*(11*Nat.clog 2 (M+1)+82)+8*M+23

theorem phaseProgram_correct (M count source base : ℕ) (D : ℝ) (a b : ℕ → ℂ)
    (hD : 1≤D) (hSpacing : 2*(M:ℝ)≤D) (hCount : count≤M)
    (hBefore : source+4*count≤base)
    (s : MachineState) (hp : s.pc=0) (hM : s.indices 37000=M)
    (hc : s.indices 37023=count) (hs : s.indices 37020=source) (hb : s.indices 37021=base)
    (hWord : s.registers 31=D) (hRows : SourceRows s source count a b) :
    ∃ ticks f q,execute phaseProgram ticks s=some f ∧ Halted phaseProgram f ∧
      f.pc=122 ∧ ticks≤phaseClock M count ∧ f.indices 1=q ∧ q≤M ∧
      (∀ i : ℕ, i<count → trialThreshold D (a i)≤‖trialValue D q (a i) (b i)‖) ∧
      (∀ z : ℕ, z<base ∨ base+(M+1)≤z → f.memory z=s.memory z) ∧
      (∀ i : ℕ, 37100 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 31 ≤ r → f.registers r=s.registers r) := by
  obtain ⟨t0,u,he0,hpu,ht0,hu0,hInv0⟩:=prepare_correct M count source base D a b s hp hM hc hs hb hWord
  obtain ⟨t1,v,he1,hpv,ht1,hInv⟩:=loop_correct s M count source base D a b hD hSpacing hBefore hRows u hpu hu0 hInv0
  obtain ⟨p,hframe,E,hcard,hwords,hpasses⟩:=hInv
  have bits : ∀ j : ℕ, j≤M → v.memory (base+j)=0 ∨ v.memory (base+j)=1 := by
    intro j hj
    rw [hwords j hj]
    by_cases h : j∈E <;> simp [h]
  have hole : ∃ j : ℕ, j≤M ∧ v.memory (base+j)=0 := by
    obtain ⟨j,hj,hn⟩:=exists_unmarked M count E hcard (by omega)
    refine ⟨j,hj,?_⟩
    rw [hwords j hj]
    simp [hn]
  obtain ⟨t2,f,q,he2,hh,hpf,ht2,hq,hqM,hzero,hmemzero,hfirst,hmem,hidx,hreal⟩:=
    scanProgram_in_caller beforeScan [] .halt M base v
      (by simpa only [beforeScan_length] using hpv) p.base_eq bits hole
  rw [←as_scan_embed] at he2 hh
  refine ⟨t0+t1+t2,f,q,?_,hh,?_,?_,hq,hqM,?_,?_,?_,?_⟩
  · rw [execute_add,execute_add,he0,Option.bind_some,he1,Option.bind_some];exact he2
  · simpa only [beforeScan_length] using hpf
  · unfold phaseClock
    omega
  · exact zero_flag_passes D M count base a b E v.memory hwords hpasses q hqM hmemzero
  · intro z hz
    rw [hmem]
    exact hframe z hz
  · intro i hi
    exact (hidx i (by omega)).trans (p.indicesFrame i hi)
  · intro r hr
    exact (hreal r (by omega)).trans (p.registersFrame r hr)

def leftWord (memory : ℕ → ℝ) (source j : ℕ) : ℂ :=
  ⟨memory (source+4*j),memory (source+4*j+1)⟩
def rightWord (memory : ℕ → ℝ) (source j : ℕ) : ℂ :=
  ⟨memory (source+4*j+2),memory (source+4*j+3)⟩

/-- The final ordinary-word client derives every node, flag, invariant and
stopping index. No prior bit array or successful trial is supplied. -/
theorem phaseProgram_words_correct (M count source base : ℕ) (D : ℝ)
    (hD : 1≤D) (hSpacing : 2*(M:ℝ)≤D) (hCount : count≤M)
    (hBefore : source+4*count≤base)
    (s : MachineState) (hp : s.pc=0) (hM : s.indices 37000=M)
    (hc : s.indices 37023=count) (hs : s.indices 37020=source) (hb : s.indices 37021=base)
    (hWord : s.registers 31=D) :
    ∃ ticks f q,execute phaseProgram ticks s=some f ∧ Halted phaseProgram f ∧
      f.pc=122 ∧ ticks≤phaseClock M count ∧ f.indices 1=q ∧ q≤M ∧
      (∀ i : ℕ, i<count → trialThreshold D (leftWord s.memory source i)≤
        ‖trialValue D q (leftWord s.memory source i) (rightWord s.memory source i)‖) ∧
      (∀ z : ℕ, z<base ∨ base+(M+1)≤z → f.memory z=s.memory z) ∧
      (∀ i : ℕ, 37100 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 31 ≤ r → f.registers r=s.registers r) := by
  apply phaseProgram_correct M count source base D (leftWord s.memory source) (rightWord s.memory source)
    hD hSpacing hCount hBefore s hp hM hc hs hb hWord
  intro j hj
  exact ⟨rfl,rfl,rfl,rfl⟩

end NLAPhaseFlagExecution
