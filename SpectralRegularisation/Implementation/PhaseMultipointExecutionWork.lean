module

public import SpectralRegularisation.Implementation.PhaseMultipointSuffixWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseMultipointExecution
open DeterministicSpectralRegularisation
open NLAPhaseMultipointProgram NLAPhaseMultipointCode NLAPhaseMultipointGrid
open NLAPhaseMultipointEvaluation NLAPhaseMultipointAnalytic NLAPhaseMultipointPrefix NLAPhaseMultipointSuffix

def phaseClock (k N : ℕ) : ℕ :=
  NLAPolynomialMultipointExecution.multipointClock k N (sampleCount N)+88*(mesh N+1)+12*sampleCount N+83
def phaseEnd (k N B : ℕ) : ℕ := max (evaluationArena N B) (evaluationEnd k N B)

theorem phaseProgram_correct (k N psrc B : ℕ) (hk : 2≤k) (hN : 0<N)
    (radius : ℝ) (hRadius : 0<radius) (p : Polynomial ℂ)
    (hpDegree : p.degree<(N:WithBot ℕ)) (hBefore : psrc+2*N≤B)
    (s : MachineState) (hp : s.pc=0) (hCount : s.indices 0=N)
    (hP : s.indices 15=psrc) (hB : s.indices 17=B) (hWord : s.registers 40=radius)
    (hPWords : ∀ i : ℕ, i<N → NLAPolynomialDegree.readComplex s.memory psrc i=p.coeff i) :
    ∃ ticks f j,execute (phaseProgram k) ticks s=some f ∧ Halted (phaseProgram k) f ∧
      f.pc=address k 8+6 ∧ ticks≤phaseClock k N ∧ j<sampleCount N ∧ f.indices 1=j ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=NLACayleyGridMachine.flatSample (mesh N) radius j ∧
      ‖(⟨f.registers 4,f.registers 5⟩:ℂ)‖=radius ∧
      (49/50:ℝ)*sSup ((fun z : ℂ=>‖p.eval z‖) '' Metric.sphere 0 radius)≤
        ‖p.eval (⟨f.registers 4,f.registers 5⟩:ℂ)‖ ∧
      (∀ z : ℕ, z<B ∨ phaseEnd k N B≤z → f.memory z=s.memory z) ∧
      (∀ i : ℕ, 38100 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ, 41 ≤ r → f.registers r=s.registers r) := by
  obtain ⟨t0,u,he0,hpu,ht0,hcu,hmu,hiu,hru⟩:=grid_prefix k N psrc B hN radius s hp hCount hP hB hWord
  have uPrefix : ∀ z : ℕ,z<B → u.memory z=s.memory z := by
    intro z hz
    rw [hmu]
    exact NLACayleyGridMachine.writeSamples_outside s.memory B _ (sampleCount N) z (Or.inl hz)
  have uWords : ∀ i : ℕ,i<N → NLAPolynomialDegree.readComplex u.memory psrc i=p.coeff i := by
    intro i hi
    exact (read_complex_prefix s.memory u.memory N psrc B hBefore uPrefix i hi).trans (hPWords i hi)
  have uPoints : ∀ i : ℕ,i<sampleCount N → NLAPolynomialDegree.readComplex u.memory B i=
      NLACayleyGridMachine.flatSample (mesh N) radius i := by
    intro i hi
    rw [hmu]
    exact grid_complex_words s.memory N B radius i hi
  obtain ⟨t1,f,j,he1,hh,hpf,ht1,hj,hfj,hz,hmax,hframe,hif,hrf⟩:=
    evaluation_suffix k N psrc B hk radius p hpDegree hBefore u hpu hcu uWords uPoints
  have hmax' : ∀ i : ℕ,i<sampleCount N →
      ‖p.eval (NLACayleyGridMachine.flatSample (mesh N) radius i)‖≤
      ‖p.eval (NLACayleyGridMachine.flatSample (mesh N) radius j)‖ := by simpa only [hz] using hmax
  obtain ⟨hnorm,hnear⟩:=selected_contract N hN p hpDegree radius hRadius j hj hmax'
  refine ⟨t0+t1,f,j,?_,hh,hpf,?_,hj,hfj,hz,?_,?_,?_,?_,?_⟩
  · rw [execute_add,he0,Option.bind_some];exact he1
  · unfold phaseClock
    omega
  · simpa only [hz] using hnorm
  · simpa only [hz] using hnear
  · intro z hzOut
    have hMP : z<evaluationArena N B ∨ evaluationEnd k N B≤z := by
      rcases hzOut with hzB|hzEnd
      · left;unfold evaluationArena;omega
      · right;exact (le_max_right _ _).trans hzEnd
    have hGrid : z<B ∨ B+2*sampleCount N≤z := by
      rcases hzOut with hzB|hzEnd
      · exact Or.inl hzB
      · right
        exact (le_max_left _ _).trans hzEnd
    rw [hframe z hMP,hmu]
    exact NLACayleyGridMachine.writeSamples_outside s.memory B _ (sampleCount N) z hGrid
  · intro i hi;exact (hif i hi).trans (hiu i hi)
  · intro r hr;exact (hrf r hr).trans (hru r hr)

end NLAPhaseMultipointExecution
