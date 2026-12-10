module

public import SpectralRegularisation.Implementation.UniformMatrixRootWork
public import SpectralRegularisation.Implementation.FastRationalSchemeWork

@[expose] public section

noncomputable section
namespace NLAExternalUniformMatrixBackend

open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLAMatrixRootSetup
open NLAUniformMatrixScheduler NLAUniformMatrixRoot

/-! Specialization of the actual fixed-program backend to the separately
checked finite rational tensor scheme. This does not prove the paper's main
theorem or a whole-machine/source-model simulation theorem. -/

def StandaloneSpec (program : Program) (q R : ℕ) (ω C : ℝ) : Prop :=
  ∀ (n a b output : ℕ) (s : MachineState),
    s.pc = 0 → s.indices 1004 = n → s.indices 1005 = a → s.indices 1006 = b → s.indices 1007 = output →
    ∃ ticks final, execute program ticks s = some final ∧ Halted program final ∧
      final.pc = program.length-1 ∧
      readMatrix final.memory output n = readMatrix s.memory a n*readMatrix s.memory b n ∧
      (ticks:ℝ) ≤ C*((max 1 n : ℕ):ℝ)^ω ∧
      (∀ x, (x < output ∨ output+2*n*n ≤ x) →
        (x < rawEnd n a b output ∨ workspaceEnd q R n a b output ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1063 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i)

def CallerSpec (program : Program) (q R : ℕ) (ω C : ℝ) : Prop :=
  ∀ (before after : Program) (stop : Instruction) (n a b output : ℕ) (s : MachineState),
    s.pc = before.length → s.indices 1004 = n → s.indices 1005 = a → s.indices 1006 = b → s.indices 1007 = output →
    ∃ ticks final, execute (embedProgram before program after stop) ticks s = some final ∧
      (embedProgram before program after stop)[final.pc]? = some stop ∧
      final.pc = before.length+(program.length-1) ∧
      readMatrix final.memory output n = readMatrix s.memory a n*readMatrix s.memory b n ∧
      (ticks:ℝ) ≤ C*((max 1 n : ℕ):ℝ)^ω ∧
      (∀ x, (x < output ∨ output+2*n*n ≤ x) →
        (x < rawEnd n a b output ∨ workspaceEnd q R n a b output ≤ x) → final.memory x = s.memory x) ∧
      (∀ i, 1063 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i)

/-- All data are fixed before runtime n and memory. The actual finite program,
its exact code size, both execution interfaces and every frame are certified. -/
structure UniformBackend where
  radix : ℕ
  rank : ℕ
  radix_ge_two : 2 ≤ radix
  rank_ge_square : radix*radix ≤ rank
  scheme : NLAFixedRankMatrix.Scheme radix rank
  exponent : ℝ
  exponent_positive : 0 < exponent
  exponent_below_238 : exponent < (119/50:ℝ)
  constant : ℝ
  constant_positive : 0 < constant
  program : Program
  program_eq : program = rootProgram scheme
  program_length : program.length = (9*rank+263)*radix*radix+348
  standalone : StandaloneSpec program radix rank exponent constant
  caller : CallerSpec program radix rank exponent constant

/-- An unconditional uniform real-field RAM matrix backend with one fixed
program and exponent below2.38. The external finite-rational Scheme theorem is
used once; no rank, coefficient-table or trace witness is supplied at runtime. -/
theorem exists_uniform_backend_below_238 : Nonempty UniformBackend := by
  obtain ⟨q,R,hq,hRankSq,hGap,⟨scheme⟩⟩ := NLAFastRationalScheme.exists_fast_rational_scheme
  have hRank : q*q ≤ R := by simpa only [pow_two] using hRankSq
  obtain ⟨ω,hωPositive,hω,hNewGap⟩ := exists_positive_rank_exponent q R (119/50:ℝ) hq hRank hGap
  obtain ⟨C,hC,hClock⟩ := rootClock_exponent_bound q R ω hq hRank hNewGap
  have hOffset : (rootProgram scheme).length-1 = programSize (rootSources scheme) := by
    simp only [rootProgram,List.length_append,List.length_singleton,chainCode_length,programSize,Nat.add_sub_cancel]
  refine ⟨{
    radix := q
    rank := R
    radix_ge_two := hq
    rank_ge_square := hRank
    scheme := scheme
    exponent := ω
    exponent_positive := hωPositive
    exponent_below_238 := hω
    constant := C
    constant_positive := hC
    program := rootProgram scheme
    program_eq := rfl
    program_length := rootProgram_length scheme
    standalone := ?_
    caller := ?_ }⟩
  · intro n a b output s hpc hN hA hB hOutput
    obtain ⟨ticks,final,he,hh,hp,ht,hValue,hMemory,hIndices,hRegisters⟩ :=
      rootProgram_correct scheme hq n a b output s hpc hN hA hB hOutput
    have hTicks : (ticks:ℝ) ≤ (rootClock q R n : ℝ) := by exact_mod_cast ht
    exact ⟨ticks,final,he,hh,hp.trans hOffset.symm,hValue,hTicks.trans (hClock n),hMemory,hIndices,hRegisters⟩
  · intro before after stop n a b output s hpc hN hA hB hOutput
    obtain ⟨ticks,final,he,hh,hp,ht,hValue,hMemory,hIndices,hRegisters⟩ :=
      rootProgram_in_caller scheme hq before after stop n a b output s hpc hN hA hB hOutput
    have hTicks : (ticks:ℝ) ≤ (rootClock q R n : ℝ) := by exact_mod_cast ht
    exact ⟨ticks,final,he,hh,by simpa only [hOffset] using hp,hValue,hTicks.trans (hClock n),hMemory,hIndices,hRegisters⟩

theorem exists_fixed_program_below_238 :
    ∃ q R : ℕ, ∃ program : Program, ∃ ω, 0 < ω ∧ ω < (119/50:ℝ) ∧ ∃ C > 0,
      StandaloneSpec program q R ω C ∧ CallerSpec program q R ω C := by
  obtain ⟨backend⟩ := exists_uniform_backend_below_238
  exact ⟨backend.radix,backend.rank,backend.program,backend.exponent,backend.exponent_positive,
    backend.exponent_below_238,backend.constant,backend.constant_positive,backend.standalone,backend.caller⟩

end NLAExternalUniformMatrixBackend

