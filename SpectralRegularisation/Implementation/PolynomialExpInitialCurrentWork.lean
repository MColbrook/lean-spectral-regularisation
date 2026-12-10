module

public import SpectralRegularisation.Implementation.PolynomialExpInitialLayoutWork

@[expose] public section

noncomputable section
set_option maxRecDepth 8192
namespace NLAPolynomialExpInitialCurrent
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
open NLAPolynomialExpProgram NLAPolynomialExpSetup NLAPolynomialExpProjection
open NLAPolynomialExpState NLAPolynomialExpPrimitiveCalls NLAPolynomialExpLayout

theorem initial_current_execution (k d B : ℕ) (s : MachineState) (hpc : s.pc=address k 5)
    (hData : RoundData k d B s) :
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 9 ∧
      ticks≤8*(2^d)+18 ∧ (∀ i<2^d, readComplex final.memory (currentBase (2^d) B) i=(1 : Polynomial ℂ).coeff i) ∧
      (∀ z, z<currentBase (2^d) B ∨ currentBase (2^d) B+2*(2^d)≤z → final.memory z=s.memory z) ∧
      (∀ r, 5000≤r → r≤5020 → final.indices r=s.indices r) ∧
      (∀ r, 5050≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  let P := 2^d
  let F := currentBase P B
  let za := prepared k 5 6 zeroAssignments s
  have heZA : execute (rootProgram k) 4 s=some za := setup_execution k 5 6 zeroAssignments (by decide) rfl s hpc
  have hmZA : za.memory=s.memory := setup_memory k 5 6 zeroAssignments s
  have hiZA (r : ℕ) (hLo : 5000≤r) (hHi : r≤5020) : za.indices r=s.indices r := by
    apply setup_index
    simp [zeroAssignments,NLANaturalIndexCode.destination]
    omega
  have hvZA := small_values {s with pc := 0}
  obtain ⟨tz,zeroed,heZero,hpcZero,htZero,hwZero,hmZero,hiZero,hrZero⟩ :=
    zero_execution k P F za (prepared_pc k 5 6 zeroAssignments s)
      (hvZA.1.trans hData.twice) (hvZA.2.1.trans hData.currentPointer)
  have hiZ (r : ℕ) (hLo : 5000≤r) (hHi : r≤5020) : zeroed.indices r=s.indices r :=
    (hiZero r (by omega)).trans (hiZA r hLo hHi)
  let ia := prepared k 7 8 firstIncrementAssignments zeroed
  have heIA : execute (rootProgram k) 3 zeroed=some ia :=
    setup_execution k 7 8 firstIncrementAssignments (by decide) rfl zeroed hpcZero
  have hmIA : ia.memory=zeroed.memory := setup_memory k 7 8 firstIncrementAssignments zeroed
  have hiIA (r : ℕ) (hLo : 5000≤r) (hHi : r≤5020) : ia.indices r=s.indices r := by
    have hx : ia.indices r=zeroed.indices r := by
      apply setup_index
      simp [firstIncrementAssignments,NLANaturalIndexCode.destination]
      omega
    exact hx.trans (hiZ r hLo hHi)
  have hBase : ia.indices 15=F := (small_values {zeroed with pc := 0}).2.2.1.trans
    ((hiZ 5014 (by decide) (by decide)).trans hData.currentPointer)
  obtain ⟨final,heIncrement,hpcFinal,hwIncrement,hmIncrement,hiIncrement,hrIncrement⟩ :=
    increment_execution k 8 9 P F (by decide) rfl (pow_pos (by decide) _) 0 ia
      (prepared_pc k 7 8 firstIncrementAssignments zeroed) hBase (by simpa only [hmIA] using hwZero)
  refine ⟨4+(tz+(3+5)),final,?_,hpcFinal,by omega,?_,?_,?_,?_,?_⟩
  · rw [execute_add,heZA,Option.bind_some,execute_add,heZero,Option.bind_some,
      execute_add,heIA,Option.bind_some,heIncrement]
  · simpa only [zero_add] using hwIncrement
  · intro z hz
    change z<F ∨ F+2*P≤z at hz
    have hn : z≠F := by rcases hz with hz|hz;omega;have hP : 0<P := pow_pos (by decide) _;omega
    exact (hmIncrement z hn).trans ((congrFun hmIA z).trans ((hmZero z hz).trans (congrFun hmZA z)))
  · intro r hLo hHi;exact (congrFun hiIncrement r).trans (hiIA r hLo hHi)
  · intro r hr
    exact (congrFun hiIncrement r).trans ((setup_high_frame k 7 8 firstIncrementAssignments zeroed (by simp) r hr).trans
      ((hiZero r (by omega)).trans (setup_high_frame k 5 6 zeroAssignments s (by simp) r hr)))
  · intro r hr
    exact (hrIncrement r (by omega)).trans ((congrFun (setup_registers k 7 8 firstIncrementAssignments zeroed) r).trans
      ((hrZero r (by omega)).trans (congrFun (setup_registers k 5 6 zeroAssignments s) r)))

end NLAPolynomialExpInitialCurrent
