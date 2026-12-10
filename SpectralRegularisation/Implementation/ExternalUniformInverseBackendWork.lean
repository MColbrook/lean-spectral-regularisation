module

public import SpectralRegularisation.Implementation.UniformGramInverseRuntimeWork
public import SpectralRegularisation.Implementation.FastRationalSchemeWork

@[expose] public section

noncomputable section
namespace NLAExternalUniformInverseBackend
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLAMatrixMemoryRefinement
open NLAUniformGramInverseRootProgram NLAUniformGramInverseRootSetup NLAUniformGramInverseRoot
open NLAUniformGramInverseRuntime

def StandaloneSpec (program : Program) (q R : ℕ) (ω C : ℝ) : Prop :=
  ∀ (n a out : ℕ) (s : MachineState), s.pc = 0 → s.indices 1300 = n → s.indices 1301 = a → s.indices 1302 = out →
    IsUnit (readMatrix s.memory a n) →
    ∃ ticks final, execute program ticks s = some final ∧ Halted program final ∧ final.pc = program.length-1 ∧
      (ticks:ℝ) ≤ C*((max 1 n:ℕ):ℝ)^ω ∧
      readMatrix final.memory out n*readMatrix s.memory a n = 1 ∧
      readMatrix s.memory a n*readMatrix final.memory out n = 1 ∧
      (∀ x, (x < out ∨ out+2*n*n ≤ x) → (x < freshBase n a out ∨ workspaceEnd q R n a out ≤ x) →
        final.memory x = s.memory x) ∧
      (∀ i, 1300 ≤ i → final.indices i = s.indices i) ∧ (∀ i, 9 ≤ i → final.registers i = s.registers i)

def CallerSpec (program : Program) (q R : ℕ) (ω C : ℝ) : Prop :=
  ∀ (before after : Program) (stop : Instruction) (n a out : ℕ) (s : MachineState),
    s.pc = before.length → s.indices 1300 = n → s.indices 1301 = a → s.indices 1302 = out → IsUnit (readMatrix s.memory a n) →
    ∃ ticks final, execute (embedProgram before program after stop) ticks s = some final ∧
      (embedProgram before program after stop)[final.pc]? = some stop ∧ final.pc = before.length+(program.length-1) ∧
      (ticks:ℝ) ≤ C*((max 1 n:ℕ):ℝ)^ω ∧
      readMatrix final.memory out n*readMatrix s.memory a n = 1 ∧
      readMatrix s.memory a n*readMatrix final.memory out n = 1 ∧
      (∀ x, (x < out ∨ out+2*n*n ≤ x) → (x < freshBase n a out ∨ workspaceEnd q R n a out ≤ x) →
        final.memory x = s.memory x) ∧
      (∀ i, 1300 ≤ i → final.indices i = s.indices i) ∧ (∀ i, 9 ≤ i → final.registers i = s.registers i)

/-- All code, coefficients, exponent and constants precede runtime n/arrays.
The Gram trick is exact real-field arithmetic; no stability claim is made. -/
structure UniformInverseBackend where
  radix : ℕ
  rank : ℕ
  radix_ge_two : 2 ≤ radix
  rank_ge_square : radix*radix ≤ rank
  scheme : NLAFixedRankMatrix.Scheme radix rank
  exponent : ℝ
  exponent_above_two : 2 < exponent
  exponent_below_238 : exponent < (119/50:ℝ)
  constant : ℝ
  constant_positive : 0 < constant
  program : Program
  program_eq : program = rootProgram scheme
  program_length : program.length = programSize (rootSources scheme)+1
  standalone : StandaloneSpec program radix rank exponent constant
  caller : CallerSpec program radix rank exponent constant

theorem exists_uniform_inverse_backend_below_238 : Nonempty UniformInverseBackend := by
  obtain ⟨q,R,hq,hRankSq,hGap,⟨scheme⟩⟩ := NLAFastRationalScheme.exists_fast_rational_scheme
  have hRank : q*q ≤ R := by simpa only [pow_two] using hRankSq
  obtain ⟨ω,hTwo,hω,C,hC,hClock⟩ := rootClock_strict_exponent q R (119/50:ℝ) hq hRank hGap
  have hLength : (rootProgram scheme).length = programSize (rootSources scheme)+1 := by
    simp [rootProgram,chainCode_length,programSize]
  have hOffset : (rootProgram scheme).length-1 = programSize (rootSources scheme) := by omega
  refine ⟨{
    radix := q
    rank := R
    radix_ge_two := hq
    rank_ge_square := hRank
    scheme := scheme
    exponent := ω
    exponent_above_two := hTwo
    exponent_below_238 := hω
    constant := C
    constant_positive := hC
    program := rootProgram scheme
    program_eq := rfl
    program_length := hLength
    standalone := ?_
    caller := ?_ }⟩
  · intro n a out s hpc hN hA hOut hUnit
    obtain ⟨ticks,final,he,hh,hp,ht,hLeft,hRight,hm,hi,hr⟩ := rootProgram_correct scheme hq n a out s hpc hN hA hOut hUnit
    refine ⟨ticks,final,he,hh,?_,?_,hLeft,hRight,hm,hi,hr⟩
    · rw [hOffset]
      exact hp
    · exact (by exact_mod_cast ht : (ticks:ℝ) ≤ rootClock q R n).trans (hClock n)
  · intro before after stop n a out s hpc hN hA hOut hUnit
    obtain ⟨ticks,final,he,hs,hp,ht,hLeft,hRight,hm,hi,hr⟩ := rootProgram_in_caller scheme hq before after stop n a out
      s hpc hN hA hOut hUnit
    refine ⟨ticks,final,he,hs,?_,?_,hLeft,hRight,hm,hi,hr⟩
    · rw [hOffset]
      exact hp
    · exact (by exact_mod_cast ht : (ticks:ℝ) ≤ rootClock q R n).trans (hClock n)

/-- There is ONE finite ordinary-input program before all runtime sizes,
matrices, callers and memory states. This is not a family of n-sized circuits. -/
theorem exists_fixed_inverse_program_below_238 :
    ∃ (q R : ℕ) (ω C : ℝ) (program : Program), 2 ≤ q ∧ q*q ≤ R ∧ 2 < ω ∧ ω < (119/50:ℝ) ∧ 0 < C ∧
      StandaloneSpec program q R ω C ∧ CallerSpec program q R ω C := by
  obtain ⟨backend⟩ := exists_uniform_inverse_backend_below_238
  exact ⟨backend.radix,backend.rank,backend.exponent,backend.constant,backend.program,
    backend.radix_ge_two,backend.rank_ge_square,backend.exponent_above_two,backend.exponent_below_238,
    backend.constant_positive,backend.standalone,backend.caller⟩

end NLAExternalUniformInverseBackend
