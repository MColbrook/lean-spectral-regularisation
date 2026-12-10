module

/- One fixed ordinary-input program computes its dyadic power, executes
   all Graeffe steps, allocates its hull arena and scans all coefficients.
   Roots and zero partitions occur only in the mathematical interpretation;
   every child execution and bridge is derived below. -/
public import SpectralRegularisation.Implementation.GraeffeHullControlWork
public import SpectralRegularisation.Implementation.GraeffeScheduledCallerWork

@[expose] public section

noncomputable section
namespace NLAGraeffeHullExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAHullWordStack NLAHullCoefficientScanControl NLAHullCoefficientScanLoop
open NLACoefficientHullMemory NLAGraeffeProgramExecution NLARootSquaringSchedule
open NLAGraeffeScheduledProgram NLAGraeffeHullControl NLAPolynomialZeroHullProgram
open scoped BigOperators

def program (k : ℕ) : Program := hullProgram (poweredProgram k) (6+67*k)
def hullBase (k count arena : ℕ) : ℕ := arena+arenaWords k count
def clock (k m : ℕ) : ℕ :=
  exponent m*(graeffeClock k (m+1)+5)+24+200*(m+2)*(Nat.clog 2 (m+2)+1)

theorem program_correct (k m source arena : ℕ) (hk : 2 ≤ k)
    (p : ℂ[X]) (roots : Fin m → ℂ) (hFactor : p = ∏ i, (Polynomial.X-Polynomial.C (roots i)))
    (hSeparate : source+2*(m+1) ≤ arena) (s : MachineState) (hpc : s.pc = 0)
    (hCount : s.indices 0 = m+1) (hSource : s.indices 15 = source) (hArena : s.indices 17 = arena)
    (hWords : ∀ i < m+1, readComplex s.memory source i = p.coeff i) :
    ∃ ticks final vertices, execute (program k) ticks s = some final ∧ Halted (program k) final ∧
      ticks ≤ clock k m ∧ final.indices 3405 = rootPower m ∧
      final.indices 170 = vertices.length ∧ final.indices 171 = hullBase k (m+1) arena ∧
      StackRep final.memory (hullBase k (m+1) arena) vertices ∧
      vertices.map toLogVertex = (NLACoefficientHull.coefficientHull
        (NLARootZeroSplit.powerFactor roots (rootPower m))).map
          (NLAHullIndexShift.shift (NLARootZeroSplit.zeroCount roots)) ∧
      vertices.length ≤ m+1 ∧
      (∀ v ∈ vertices, 0 < v.2 ∧ v.1 < m+1 ∧ v.2 = Complex.normSq
        ((∏ j, (Polynomial.X-Polynomial.C (roots j^(rootPower m)))).coeff v.1)) ∧
      (∀ i < m+1, readComplex final.memory source i =
        (∏ j, (Polynomial.X-Polynomial.C (roots j^(rootPower m)))).coeff i) ∧
      (∀ x, (x < source ∨ source+2*(m+1) ≤ x) →
        (x < arena ∨ arena+arenaWords k (m+1) ≤ x) →
        (x < hullBase k (m+1) arena ∨ hullBase k (m+1) arena+2*(m+1) ≤ x) →
          final.memory x = s.memory x) ∧
      (∀ r, 3503 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 235 ≤ r → final.registers r = s.registers r) := by
  let code := poweredProgram k
  let mult := 6+67*k
  have hProgram : program k = embedProgram [] code
      (bridgeCode code mult++scanProgram.map (relocateInstruction (code.length+5) .halt))
      (.indexLiteral 3500 0 code.length) := program_as_transform code mult
  obtain ⟨ta,a,haRun,haStop,haClock,haK,haN,haLower,haPositive,haUpper,haLeast,
      haCount,haSource,haArena,haWords,haMemory,haIndices,haReal⟩ :=
    NLAGraeffeScheduledCaller.poweredProgram_in_caller []
      (bridgeCode code mult++scanProgram.map (relocateInstruction (code.length+5) .halt))
      (.indexLiteral 3500 0 code.length) k m source arena hk p roots hFactor hSeparate s hpc
      hCount hSource hArena hWords
  rw [←hProgram] at haRun haStop
  have hBridge := bridge_execute code mult a haStop
  change execute (program k) 6 a = some (bridgeState code mult a) at hBridge
  have hArguments := bridge_arguments code mult (m+1) source arena a haCount haSource haArena
  have hCountEq : NLARootZeroSplit.zeroCount roots+((NLARootZeroSplit.nonzeroIndices roots).card+1) = m+1 := by
    have h := NLARootZeroSplit.count_balance roots;omega
  have hHullSeparate : source+2*(m+1) ≤ hullBase k (m+1) arena := by
    unfold hullBase
    omega
  have hInitialWords : CoefficientWords
      (Polynomial.X^(NLARootZeroSplit.zeroCount roots)*NLARootZeroSplit.powerFactor roots (rootPower m))
      (bridgeState code mult a).memory source
      (NLARootZeroSplit.zeroCount roots+((NLARootZeroSplit.nonzeroIndices roots).card+1)) := by
    rw [hCountEq,←NLARootZeroSplit.powered_factorization roots (rootPower m) (rootPower_positive m)]
    intro i hi
    exact haWords i hi
  obtain ⟨tb,b,vertices,hbRun,hbStop,hbPc,hbLength,hbRep,hbHull,hbBound,hbWordInfo,hbMemory,hbIndices,hbReal,hbClock⟩ :=
    scanProgram_zero_hull_in_caller (beforeScan code mult) [] .halt
      (NLARootZeroSplit.powerFactor roots (rootPower m)) (NLARootZeroSplit.zeroCount roots)
      ((NLARootZeroSplit.nonzeroIndices roots).card+1) source (hullBase k (m+1) arena)
      (bridgeState code mult a) (by rw [beforeScan_length];rfl)
      hArguments.2.1 (by simpa only [hullBase,arenaWords,mult] using hArguments.2.2.1)
      (hArguments.2.2.2.trans hCountEq.symm)
      (Or.inl (by simpa only [hCountEq] using hHullSeparate)) hInitialWords
      (by rw [NLARootZeroSplit.powerFactor_natDegree];omega)
      (NLARootZeroSplit.powerFactor_constant_ne_zero roots (rootPower m))
  change execute (program k) tb (bridgeState code mult a) = some b at hbRun
  change Halted (program k) b at hbStop
  rw [hCountEq] at hbBound hbWordInfo hbMemory hbClock
  have hScanClock : tb ≤ 200*(m+2)*(Nat.clog 2 (m+2)+1) := by
    simpa only [show m+1+1 = m+2 by omega] using hbClock
  rw [←NLARootZeroSplit.powered_factorization roots (rootPower m) (rootPower_positive m)] at hbWordInfo
  have hRun : execute (program k) (ta+6+tb) s = some b := by
    rw [show ta+6+tb = ta+(6+tb) by omega,execute_add,haRun,Option.bind_some,
      execute_add,hBridge,Option.bind_some]
    exact hbRun
  refine ⟨ta+6+tb,b,vertices,hRun,hbStop,?_,?_,hbLength,?_,hbRep,hbHull,hbBound,hbWordInfo,?_,?_,?_,?_⟩
  · unfold clock
    omega
  · have h := hbIndices 3405 (by decide) (by decide)
    exact h.trans (by simpa [bridgeState] using haN)
  · have h := hbIndices 171 (by decide) (by decide)
    exact h.trans (by simpa only [hullBase,arenaWords,mult] using hArguments.2.2.1)
  · intro i hi
    rw [NLAGraeffeProgramCaches.readComplex_frame (bridgeState code mult a).memory b.memory source
      (hullBase k (m+1) arena) (2*(m+1)) i hbMemory (Or.inl (by omega))]
    exact haWords i hi
  · intro x hs ha hh
    exact (hbMemory x hh).trans (haMemory x hs ha)
  · intro r hr
    have hn : r ∉ indexScratch := by
      simp only [indexScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
      omega
    exact (hbIndices r (by omega) hn).trans
      ((bridge_high_indices code mult a r hr).trans (haIndices r (by omega)))
  · intro r hr
    have hn : r ∉ registerScratch := by
      simp only [registerScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
      omega
    exact (hbReal r (by omega) hn).trans (haReal r (by omega))

end NLAGraeffeHullExecution
end
