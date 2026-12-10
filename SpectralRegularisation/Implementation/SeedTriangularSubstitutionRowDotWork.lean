module

public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionRowParametersWork
public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionRowArithmeticWork
public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionMemoryWork

@[expose] public section

/-! Actual row dot and denominator preparation. The only memory layout
premises place T and nu before S, and S before the four scratch words. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionRowDot
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAComplexSelectionMemory
  NLASeedTriangularSubstitutionRowProgram NLASeedTriangularSubstitutionRowSetup
  NLASeedTriangularSubstitutionRowParameters NLASeedTriangularSubstitutionRowArithmetic
  NLASeedTriangularSubstitutionMemory

def divisor (initial : MachineState) : ℂ :=
  word initial.memory (initial.indices 101002) (initial.indices 101100)-
    word initial.memory (initial.indices 101001)
      (initial.indices 101101*initial.indices 101000+initial.indices 101101)

theorem word_prefix (a b : ℕ → ℝ) (base boundary : ℕ)
    (hb : base+1 < boundary) (hm : ∀ x,x < boundary → b x=a x) :
    word b base 0=word a base 0 := by
  apply Complex.ext
  · exact hm base (by omega)
  · exact hm (base+1) hb

structure PreparedResult (initial current : MachineState) : Prop where
  pointers : Pointers initial current
  numerator : word current.memory (initial.indices 101004) 0=
    rowDot initial.memory (initial.indices 101000) (initial.indices 101001) (initial.indices 101003)
      (initial.indices 101101) (initial.indices 101100)
  denominator : word current.memory (initial.indices 101004+2) 0=divisor initial
  memory : ∀ x,x < initial.indices 101004 ∨ initial.indices 101004+4 ≤ x →
    current.memory x=initial.memory x

theorem dot_denominator_execution (initial : MachineState) (hp : initial.pc=0)
    (hi : initial.indices 101101 < initial.indices 101000)
    (hj : initial.indices 101100 < initial.indices 101000)
    (hT : initial.indices 101001+2*(initial.indices 101000*initial.indices 101000) ≤ initial.indices 101003)
    (hV : initial.indices 101002+2*initial.indices 101000 ≤ initial.indices 101003)
    (hS : initial.indices 101003+2*(initial.indices 101000*initial.indices 101000) ≤ initial.indices 101004) :
    ∃ current,execute rowProgram (18*initial.indices 101000+45) initial=some current ∧
      current.pc=address 3 ∧ PreparedResult initial current := by
  let preparedRaw:=run setupAssignments {initial with pc:=0}
  let prepared:=callResult 0 1 preparedRaw
  have hsRaw:=program_correct setupAssignments {initial with pc:=0} rfl
  have heSetup : execute rowProgram 23 initial=some prepared := by
    simpa only [setup_length] using execute_call 0 1 (program setupAssignments) (by decide) rfl
      initial preparedRaw (by simpa [address] using hp) setupAssignments.length hsRaw.1 hsRaw.2.1
  have hsP : Pointers initial prepared := by
    have h:=(prepared_pointers {initial with pc:=0}).pc_transfer initial.pc (address 1)
    simpa only [prepared,preparedRaw,callResult,relocateState] using h
  have hsMemory : prepared.memory=initial.memory := run_memory setupAssignments {initial with pc:=0}
  obtain ⟨hN0,hStride,hLeft,hRight,hOut⟩:=prepared_dot_abi {initial with pc:=0}
  have hpN0 : prepared.indices 0=initial.indices 101000 := hN0
  have hpStride : prepared.indices 1=initial.indices 101000 := hStride
  have hpLeft : prepared.indices 15=initial.indices 101001+2*(initial.indices 101101*initial.indices 101000) := hLeft
  have hpRight : prepared.indices 16=initial.indices 101003+2*initial.indices 101100 := hRight
  have hpOut : prepared.indices 17=initial.indices 101004 := hOut
  obtain ⟨dotRaw,heDotRaw,hhDot,hpcDot,hWordDotRaw,hMemoryDotRaw,hIndicesDot,hRealsDot⟩:=
    NLAOrdinaryComplexDotExecution.dotProgram_correct {prepared with pc:=0} rfl
  let dotted:=callResult 1 2 dotRaw
  have heDot : execute rowProgram (18*initial.indices 101000+12+1) prepared=some dotted := by
    have he:=execute_call 1 2 NLAOrdinaryComplexDotProgram.dotProgram (by decide) rfl
      prepared dotRaw rfl _ heDotRaw hhDot
    simpa only [hpN0] using he
  have hdP : Pointers initial dotted := hsP.transfer (fun r hr=>hIndicesDot r (by omega))
  have hdPrefix (x : ℕ) (hx : x < initial.indices 101004) : dotted.memory x=prepared.memory x := by
    exact hMemoryDotRaw x (by rw [hpOut];exact Or.inl hx)
  have hdMemory (x : ℕ) (hx : x < initial.indices 101004 ∨ initial.indices 101004+2 ≤ x) :
      dotted.memory x=initial.memory x := by
    exact (hMemoryDotRaw x (by rw [hpOut];exact hx)).trans (congrFun hsMemory x)
  have hNumerator : word dotted.memory (initial.indices 101004) 0=
      rowDot initial.memory (initial.indices 101000) (initial.indices 101001) (initial.indices 101003)
        (initial.indices 101101) (initial.indices 101100) := by
    change word dotted.memory (prepared.indices 17) 0=
      NLAOrdinaryComplexDotInvariant.prefixValue prepared (prepared.indices 0) at hWordDotRaw
    rw [hpOut,hpN0] at hWordDotRaw
    have hm:=prefixValue_row prepared (initial.indices 101000) (initial.indices 101001)
      (initial.indices 101003) (initial.indices 101101) (initial.indices 101100) hpStride hpLeft hpRight
    rw [hm,hsMemory] at hWordDotRaw
    exact hWordDotRaw
  have hAdj:=hdP.adjacency
  have hBounds:=hdP.address_bounds hi hj hT hV hS
  have hValueWord : word dotted.memory (dotted.indices 101120) 0=
      word initial.memory (initial.indices 101002) (initial.indices 101100) := by
    have hb : dotted.indices 101120+1 < initial.indices 101004 := by
      rw [←hAdj.2.1]
      exact hBounds.2.2.2.1
    have hw:=word_prefix prepared.memory dotted.memory (dotted.indices 101120)
      (initial.indices 101004) hb hdPrefix
    rw [hsMemory,hdP.value] at hw
    rw [hdP.value]
    exact hw
  have hDiagonalWord : word dotted.memory (dotted.indices 101118) 0=
      word initial.memory (initial.indices 101001) (initial.indices 101101*initial.indices 101000+initial.indices 101101) := by
    have hb : dotted.indices 101118+1 < initial.indices 101004 := by
      rw [←hAdj.1]
      exact hBounds.2.1
    have hw:=word_prefix prepared.memory dotted.memory (dotted.indices 101118)
      (initial.indices 101004) hb hdPrefix
    rw [hsMemory,hdP.diagonal] at hw
    rw [hdP.diagonal]
    exact hw
  let denominatorRaw:=denominatorResult {dotted with pc:=0}
  let current:=callResult 2 3 denominatorRaw
  have hdRaw:=denominator_execute {dotted with pc:=0} rfl
  have heDenominator : execute rowProgram 9 dotted=some current :=
    execute_call 2 3 denominatorProgram (by decide) rfl dotted denominatorRaw rfl 8 hdRaw.1 hdRaw.2.1
  have he1:=NLAScalarTrialSelector.execute_trans rowProgram 23 (18*initial.indices 101000+12+1)
    initial prepared dotted heSetup heDot
  have heAll:=NLAScalarTrialSelector.execute_trans rowProgram _ 9 initial dotted current he1 heDenominator
  refine ⟨current,?_,rfl,⟨?_,?_,?_,?_⟩⟩
  · simpa only [show 23+(18*initial.indices 101000+12+1)+9=18*initial.indices 101000+45 by omega] using heAll
  · exact hdP.transfer (fun r hr=>rfl)
  · have hr : current.memory (initial.indices 101004)=dotted.memory (initial.indices 101004) :=
      denominator_memory {dotted with pc:=0} _ (by rw [hdP.inverse];omega) (by rw [hdP.inverse_imag];omega)
    have him : current.memory (initial.indices 101004+1)=dotted.memory (initial.indices 101004+1) :=
      denominator_memory {dotted with pc:=0} _ (by rw [hdP.inverse];omega) (by rw [hdP.inverse_imag];omega)
    have hw : word current.memory (initial.indices 101004) 0=word dotted.memory (initial.indices 101004) 0 := by
      apply Complex.ext <;> assumption
    exact hw.trans hNumerator
  · have hw:=denominator_word {dotted with pc:=0} hAdj.1 hAdj.2.1 hAdj.2.2
    change word current.memory (dotted.indices 101005) 0=
      word dotted.memory (dotted.indices 101120) 0-word dotted.memory (dotted.indices 101118) 0 at hw
    rw [hdP.inverse,hValueWord,hDiagonalWord] at hw
    exact hw
  · intro x hx
    have h0 : x≠dotted.indices 101005 := by rw [hdP.inverse];rcases hx with hx|hx <;> omega
    have h1 : x≠dotted.indices 101122 := by rw [hdP.inverse_imag];rcases hx with hx|hx <;> omega
    exact (denominator_memory {dotted with pc:=0} x h0 h1).trans (hdMemory x (by rcases hx with hx|hx <;> omega))

end NLASeedTriangularSubstitutionRowDot
end
