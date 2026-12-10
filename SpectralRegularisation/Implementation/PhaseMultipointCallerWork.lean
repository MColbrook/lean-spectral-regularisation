module

public import SpectralRegularisation.Implementation.PhaseMultipointExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseMultipointCaller
open DeterministicSpectralRegularisation NLAPhaseMultipointProgram NLAPhaseMultipointExecution

theorem phaseProgram_in_caller (before after : Program) (stop : Instruction)
    (k N psrc B : ℕ) (hk : 2≤k) (hN : 0<N) (radius : ℝ) (hRadius : 0<radius)
    (p : Polynomial ℂ) (hpDegree : p.degree<(N:WithBot ℕ)) (hBefore : psrc+2*N≤B)
    (s : MachineState) (hp : s.pc=before.length) (hCount : s.indices 0=N)
    (hP : s.indices 15=psrc) (hB : s.indices 17=B) (hWord : s.registers 40=radius)
    (hPWords : ∀ i : ℕ, i<N → NLAPolynomialDegree.readComplex s.memory psrc i=p.coeff i) :
    ∃ ticks f j,execute (embedProgram before (phaseProgram k) after stop) ticks s=some f ∧
      (embedProgram before (phaseProgram k) after stop)[f.pc]?=some stop ∧
      f.pc=before.length+(address k 8+6) ∧ ticks≤phaseClock k N ∧ j<sampleCount N ∧ f.indices 1=j ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=NLACayleyGridMachine.flatSample (mesh N) radius j ∧
      ‖(⟨f.registers 4,f.registers 5⟩:ℂ)‖=radius ∧
      (49/50:ℝ)*sSup ((fun z : ℂ=>‖p.eval z‖) '' Metric.sphere 0 radius)≤
        ‖p.eval (⟨f.registers 4,f.registers 5⟩:ℂ)‖ ∧
      (∀ z : ℕ, z<B ∨ phaseEnd k N B≤z → f.memory z=s.memory z) ∧
      (∀ i : ℕ, 38100 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 41 ≤ r → f.registers r=s.registers r) := by
  let initial : MachineState:={s with pc:=0}
  obtain ⟨t,f,j,he,hh,hpf,ht,hj,hfj,hz,hnorm,hnear,hmem,hidx,hreal⟩:=
    phaseProgram_correct k N psrc B hk hN radius hRadius p hpDegree hBefore initial rfl hCount hP hB hWord hPWords
  have hstart : relocateState before.length initial=s := by
    cases s;simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨t,relocateState before.length f,j,?_,?_,?_,ht,hj,hfj,hz,hnorm,hnear,hmem,hidx,hreal⟩
  · simpa only [hstart] using embedProgram_execute before (phaseProgram k) after stop t initial f he
  · exact embedProgram_halt_target before (phaseProgram k) after stop f hh
  · simp [relocateState,hpf]

end NLAPhaseMultipointCaller
