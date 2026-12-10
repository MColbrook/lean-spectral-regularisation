module

public import SpectralRegularisation.Implementation.IndividualComplexRankOneUpdateOutputWork
public import SpectralRegularisation.Implementation.FastRationalSchemeWork

@[expose] public section

/-! Intended actual generic complex rank-one update from ordinary words.
One fixed outer-product scheme, program, clock constant and padding are
chosen before all dimensions, values and states. The caller constructs
P=u*vrow, fills -t, multiplies, and subtracts B-[-tP]. Existing outer,
constant-fill and complex product/difference proofs receive zero repeated
credit. Every shared low/high ABI cache is saved and restored by code. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualComplexRankOneUpdate
open Matrix DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
  NLAPolynomialDegree NLAIndividualMatrixVector
open NLAIndividualComplexRankOneUpdateCode NLAIndividualComplexRankOneUpdateData
open scoped Matrix.Norms.L2Operator

theorem exists_fixed_program :
    ∃ (program : Program) (C padding : ℕ),0<C ∧
      ∀ initial : MachineState,
        let n:=initial.indices 0
        let B:=readMatrix initial.memory (initial.indices 111001) n
        let u:=readVector n initial.memory (initial.indices 111002)
        let vrow:=readVector n initial.memory (initial.indices 111003)
        let t:=readComplex initial.memory (initial.indices 111004) 0
        let P : CMatrix n:=Matrix.of (fun i j=>u i*vrow j)
        initial.pc=0 →
        initial.indices 111001+2*(n*n) ≤ initial.indices 31 →
        initial.indices 111002+2*n ≤ initial.indices 31 →
        initial.indices 111003+2*n ≤ initial.indices 31 →
        initial.indices 111004+2 ≤ initial.indices 31 →
        ∃ (ticks : ℕ) (final : MachineState),
          execute program ticks initial=some final ∧ Halted program final ∧
          ticks ≤ C*(n+1)^2 ∧
          final.indices 0=n ∧ final.indices 4500=initial.indices 4500 ∧
          (∀ i,15 ≤ i → i ≤ 35 → i≠31 → final.indices i=initial.indices i) ∧
          (∀ i,90000 ≤ i → (i < 111000 ∨ 112000 ≤ i) → final.indices i=initial.indices i) ∧
          (∀ i,i∈[111001,111002,111003,111004] → final.indices i=initial.indices i) ∧
          final.indices 111010=initial.indices 31 ∧
          final.indices 111011=initial.indices 31+4*(n*n)+2*n+padding ∧
          final.indices 111012=final.indices 111011+2*(n*n) ∧
          final.indices 111013=final.indices 111012+2*(n*n) ∧
          final.indices 31=initial.indices 31+10*(n*n)+2*n+padding ∧
          final.indices 31 ≤ initial.indices 31+C*(n+1)^2 ∧
          (∀ slot,slot∈[111010,111011,111012,111013] →
            initial.indices 31 ≤ final.indices slot ∧ final.indices slot+2*(n*n) ≤ final.indices 31) ∧
          readMatrix final.memory (final.indices 111010) n=P ∧
          readMatrix final.memory (final.indices 111011) n=Matrix.of (fun _ _=> -t) ∧
          readMatrix final.memory (final.indices 111012) n= (-t) • P ∧
          readMatrix final.memory (final.indices 111013) n=B+t • P ∧
          (∀ address,address < initial.indices 31 ∨ final.indices 31 ≤ address →
            final.memory address=initial.memory address) ∧
          (∀ r,10 ≤ r → final.registers r=initial.registers r) := by
  obtain ⟨q,R,hq,hRank,hGap,⟨scheme⟩⟩:=NLAFastRationalScheme.exists_fast_rational_scheme
  refine ⟨updateProgram scheme,coefficient q R,NLARootOldPoleOuterLayout.paddingCost q R,
    coefficient_positive q R,?_⟩
  intro initial
  dsimp only
  intro hp hB hU hRow hT
  obtain ⟨ticks,final,hExec,hHalted,hClock,hResult⟩:=program_correct scheme hq initial hp hB hU hRow hT
  have hMatrices:=hResult.physical_matrices
  obtain ⟨hP,hF,hS,hOutput⟩:=hResult.pointer_values
  refine ⟨ticks,final,hExec,hHalted,hClock,hResult.dimension,hResult.bits,hResult.metadata,hResult.high,
    hResult.persistent.parameters.input,hP,hF,hS,hOutput,hResult.frontier,hResult.frontier_bound,
    hResult.output_spans,hMatrices.1,hMatrices.2.1,hMatrices.2.2.1,hMatrices.2.2.2,?_,hResult.persistent.reals⟩
  intro address hAddress
  apply hResult.persistent.memory
  simpa only [hResult.frontier] using hAddress

end NLAIndividualComplexRankOneUpdate
end
