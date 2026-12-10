module

public import SpectralRegularisation.Implementation.GraeffeProgramPrefixWork
public import SpectralRegularisation.Implementation.GraeffeConvolutionCallWork

@[expose] public section

noncomputable section
namespace NLAGraeffeProgramExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAGraeffeProgramControl NLAGraeffeProgramCaches NLAGraeffeProgramPrefix NLAGraeffeConvolutionCall

def graeffeClock (k count : ℕ) : ℕ := NLAToomRootExecution.rootClock k count+25*count+38
def arenaWords (k count : ℕ) : ℕ := (6+67*k)*count

/-- One finite ordinary-input Graeffe program executes antipodal copy, the
    concrete uniform Toom convolution and even contraction, including every
    bridge and restoration. The true-degree condition is mathematical input
    interpretation, not a supplied sign, factorization or execution witness. -/
theorem graeffeProgram_correct (k m source arena : ℕ) (hk : 2 ≤ k)
    (p : Polynomial ℂ) (hDegree : p.natDegree = m)
    (hSeparate : source+2*(m+1) ≤ arena) (s : MachineState)
    (hpc : s.pc = 0) (hCount : s.indices 0 = m+1)
    (hSource : s.indices 15 = source) (hArena : s.indices 17 = arena)
    (hWords : ∀ i < m+1, readComplex s.memory source i = p.coeff i) :
    ∃ ticks final, execute (graeffeProgram (NLAToomRootProgram.rootProgram k)) ticks s = some final ∧
      Halted (graeffeProgram (NLAToomRootProgram.rootProgram k)) final ∧
      final.pc = 60+(NLAToomRootProgram.rootProgram k).length ∧ ticks ≤ graeffeClock k (m+1) ∧
      final.indices 0 = m+1 ∧ final.indices 15 = source ∧ final.indices 17 = arena ∧
      final.registers 32 = (-1 : ℝ)^m ∧
      (∀ i < m+1, readComplex final.memory source i = (NLAGraeffeRootSquaring.rootSquare p).coeff i) ∧
      (∀ x, (x < source ∨ source+2*(m+1) ≤ x) →
        (x < arena ∨ arena+arenaWords k (m+1) ≤ x) → final.memory x = s.memory x) ∧
      (∀ r, 3107 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 33 ≤ r → final.registers r = s.registers r) := by
  let code := NLAToomRootProgram.rootProgram k
  have hp : p.degree < (m+1 : ℕ) := lt_of_le_of_lt p.degree_le_natDegree (by
    rw [hDegree];exact_mod_cast (Nat.lt_succ_self m))
  have hq : (p.comp (-Polynomial.X)).degree < (m+1 : ℕ) := by
    simpa only [Polynomial.degree_comp_neg_X] using hp
  obtain ⟨tp,a,haRun,haPc,haClock,haCache,ha0,ha1,ha15,ha16,ha17,ha18,haSign,
      haSource,haAntipodal,haMemory,haIndices,haReal⟩ :=
    prefix_correct code m source arena p hp hSeparate s hpc hCount hSource hArena hWords
  obtain ⟨tc,b,hbRun,hbStop,hbClock,hbWords,hbMemory,hbIndices,hbReal⟩ :=
    convolution_call k (m+1) source arena hk (by omega) hSeparate p (p.comp (-Polynomial.X)) hp hq
      a haPc ha0 ha15 ha16 ha17 ha18 haSource haAntipodal
  have hbCache : Caches (m+1) source arena b := haCache.transfer (by
    intro r hr;exact hbIndices r (by omega))
  have hBridge := contraction_bridge_execute code b hbStop
  have hReadyCache := hbCache.contractionReady code
  obtain ⟨hr0,hr15,hr16⟩ := contractionReady_arguments hbCache code
  have hScale : (contractionReady code b).registers 32 = (-1 : ℝ)^m :=
    (hbReal 32 (by decide)).trans haSign
  obtain ⟨te,e,heRun,heStop,hePc,heClock,heCount,heCounter,heWords,heMemory,heIndices,heReal⟩ :=
    NLAPolynomialEvenScaleLoop.evenScaleProgram_in_caller (beforeContraction code) (tailCode code)
      (.indexAdd 15 3101 3104 (59+code.length)) (m+1) (arena+2*(m+1)) source
      (fun i => (p*p.comp (-Polynomial.X)).coeff (2*i)) ((-1 : ℝ)^m)
      (Or.inr (by omega)) (contractionReady code b)
      (by simp [contractionReady,beforeContraction_length]) hr0 hr15 hr16 hScale
      (by intro i hi;exact hbWords (2*i) (by omega))
  change execute (graeffeProgram code) te (contractionReady code b) = some e at heRun
  change (graeffeProgram code)[e.pc]? = some (.indexAdd 15 3101 3104 (59+code.length)) at heStop
  have heCache : Caches (m+1) source arena e := hReadyCache.transfer (by
    intro r hr;exact heIndices r (by omega))
  have hRestore := restored_execute code e heStop heCache.zero
  have hTrace : execute (graeffeProgram code) (tp+tc+4+te+2) s = some (restored code e) := by
    rw [execute_add,execute_add,execute_add,execute_add,haRun,Option.bind_some,
      hbRun,Option.bind_some,hBridge,Option.bind_some,heRun,Option.bind_some,hRestore]
  obtain ⟨hf0,hf15,hf17⟩ := restored_arguments heCache code heCount
  have hArenaEnd : arena+2*(m+1)+4*(m+1)+NLAToomRootExecution.scratchWords k (m+1) =
      arena+arenaWords k (m+1) := by
    dsimp [NLAToomRootExecution.scratchWords,arenaWords];ring
  have hArenaSize : 2*(m+1) ≤ arenaWords k (m+1) :=
    Nat.mul_le_mul_right (m+1) (by omega : 2 ≤ 6+67*k)
  refine ⟨tp+tc+4+te+2,restored code e,hTrace,?_,rfl,?_,hf0,hf15,hf17,?_,?_,?_,?_,?_⟩
  · change (graeffeProgram code)[60+code.length]? = some .halt
    exact final_halt code
  · dsimp [graeffeClock];omega
  · change e.registers 32 = _
    exact (heReal 32 (by decide)).trans hScale
  · intro i hi
    change readComplex e.memory source i = _
    rw [NLAPolynomialEvenScaleProgram.graeffe_coeff,hDegree]
    exact heWords i hi
  · intro x hxSource hxArena
    change e.memory x = s.memory x
    rw [heMemory x hxSource]
    change b.memory x = s.memory x
    rw [hbMemory x (by rw [hArenaEnd];omega)]
    exact haMemory x (by omega)
  · intro r hr
    rw [(controller_high_indices code e r hr).2.2.2,heIndices r (by omega)]
    change (contractionReady code b).indices r = s.indices r
    rw [(controller_high_indices code b r hr).2.2.1,hbIndices r (by omega)]
    exact haIndices r hr
  · intro r hr
    change e.registers r = s.registers r
    rw [heReal r (by omega)]
    change b.registers r = s.registers r
    exact (hbReal r (by omega)).trans (haReal r hr)

end NLAGraeffeProgramExecution
end
