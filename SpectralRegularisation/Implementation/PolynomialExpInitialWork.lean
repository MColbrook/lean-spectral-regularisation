module

public import SpectralRegularisation.Implementation.PolynomialExpInitialCurrentWork

@[expose] public section

noncomputable section
set_option maxRecDepth 8192
namespace NLAPolynomialExpInitial
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
open NLAPolynomialExpProgram NLAPolynomialExpLayout NLAPolynomialExpState
open NLAPolynomialExpCapacityPrefix NLAPolynomialExpInitialLayout NLAPolynomialExpInitialCurrent

theorem initial_execution (k M N source output B : ℕ) (g : Polynomial ℂ)
    (hg : g.degree<(M:WithBot ℕ)) (hBefore : source+2*M≤B)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 0=M) (hN : s.indices 1=N)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) (hB : s.indices 17=B)
    (hWords : ∀ i<M, readComplex s.memory source i=g.coeff i) :
    let d := Nat.clog 2 (max M N)
    ∃ ticks final, execute (rootProgram k) ticks s=some final ∧ final.pc=address k 9 ∧
      ticks≤3*d+27*(2^d)+83 ∧ InputData M N source output B final ∧ RoundData k d B final ∧
      final.indices 5019=0 ∧ M≤2^d ∧ N≤2^d ∧ 0<2^d ∧ 2^d<2*max 1 (max M N) ∧
      (∀ i<2^d, readComplex final.memory B i=g.coeff i) ∧
      (∀ i<2^d, readComplex final.memory (currentBase (2^d) B) i=(1 : Polynomial ℂ).coeff i) ∧
      (∀ z, z<B ∨ B+4*(2^d)≤z → final.memory z=s.memory z) ∧
      (∀ r, 5050≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  let d := Nat.clog 2 (max M N)
  let P := 2^d
  obtain ⟨capacity,heCap,hpcCap,hInputCap,hDepth,hCapacity,hLower,hPositive,hUpper,hmCap,hrCap,hiCap⟩ :=
    capacity_prefix_execution k M N source output B s hpc hM hN hSource hOutput hB
  have hMP : M≤P := (le_max_left M N).trans hLower
  have hNP : N≤P := (le_max_right M N).trans hLower
  obtain ⟨tl,laid,heLayout,hpcLayout,htLayout,hInputLayout,hRoundLayout,hCounterLayout,hGLayout,hmLayout,hiLayout,hrLayout⟩ :=
    initial_layout_execution k d M N source output B g hg hMP hBefore capacity hpcCap hInputCap hDepth hCapacity
      (by simpa only [hmCap] using hWords)
  obtain ⟨tc,final,heCurrent,hpcFinal,htCurrent,hF,hmCurrent,hiCurrent,hiCurrentHigh,hrCurrent⟩ :=
    initial_current_execution k d B laid hpcLayout hRoundLayout
  have hInputFinal := InputData.transfer M N source output B laid final hInputLayout
    (by intro r hLo hHi;exact hiCurrent r hLo (by omega))
  have hRoundFinal := RoundData.transfer k d B laid final hRoundLayout
    (by intro r hLo hHi hNe;exact hiCurrent r (by omega) hHi)
  refine ⟨(3*d+16)+(tl+tc),final,?_,hpcFinal,?_,hInputFinal,hRoundFinal,
    (hiCurrent 5019 (by decide) (by decide)).trans hCounterLayout,hMP,hNP,hPositive,hUpper,?_,hF,?_,?_,?_⟩
  · rw [execute_add,heCap,Option.bind_some,execute_add,heLayout,Option.bind_some,heCurrent]
  · change (3*d+16)+(tl+tc)≤3*d+27*P+83
    omega
  · intro i hi
    exact (words_before_frame B P (currentBase P B) laid final (le_refl _)
      (fun z hz => hmCurrent z (Or.inl hz)) i hi).trans (hGLayout i hi)
  · intro z hz
    change z<B ∨ B+4*P≤z at hz
    have hOutCurrent : z<currentBase P B ∨ currentBase P B+2*P≤z := by
      dsimp [currentBase];omega
    have hOutLayout : z<B ∨ B+2*P≤z := by omega
    exact (hmCurrent z hOutCurrent).trans ((hmLayout z hOutLayout).trans (congrFun hmCap z))
  · intro r hr;exact (hiCurrentHigh r hr).trans ((hiLayout r hr).trans (hiCap r (by omega)))
  · intro r hr;exact (hrCurrent r hr).trans ((hrLayout r hr).trans (congrFun hrCap r))

end NLAPolynomialExpInitial
