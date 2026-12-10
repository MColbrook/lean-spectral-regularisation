module

public import SpectralRegularisation.Implementation.RootAdoptionPrecisionProgramWork
public import SpectralRegularisation.Implementation.RootInitialAdoptionPrecisionMathWork
public import SpectralRegularisation.Implementation.LocalIterationImplicitPreciseRootMatchingWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! Fixed stronger-precision implicit root producer for basis correction.
The old13-instruction precision counter, one actual Nat doubling and the
unchanged charpoly/root consumer are executed in sequence. All transfers
are charged. No dense current matrix, supplied roots, matching, or accuracy
certificate is a machine input. The retained exact clock remains explicit. -/
noncomputable section
set_option autoImplicit false
namespace NLARootAdoptionRoot
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLANaturalIndexCode
  NLALocalIterationImplicitReference NLARootLocalStagePotential
open scoped BigOperators

def sources : List Program := [NLALocalIterationRootPrecisionProgram.precisionProgram,
  NLARootAdoptionPrecisionProgram.doubleProgram,charpolyRootProgram]

def size : ℕ := (sources.map List.length).sum

def rootProgram : Program := chainCode sources 0 size++[.halt]

def timeBudget (s : MachineState) : ℝ :=
  charpolyTimeBudget (NLARootAdoptionPrecisionProgram.prepared s)+17

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted rootProgram s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,rootProgram,hp,size] using h

theorem rootProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hGeometry : Geometry initial) :
    ∃ ticks final,execute rootProgram ticks initial=some final ∧ Halted rootProgram final ∧
      final.pc=size ∧ Result (NLARootAdoptionPrecisionProgram.prepared initial) final ∧
      final.indices 4500=2*NLALocalIterationRootPrecisionProgram.requestedBits
        (order initial) (initial.indices 91010) ∧ (ticks:ℝ) ≤ timeBudget initial := by
  let rawReady:=run NLALocalIterationRootPrecisionProgram.assignments {initial with pc:=0}
  obtain ⟨heReady,hhReady,hpcReady⟩:=NLANaturalIndexCode.program_correct
    NLALocalIterationRootPrecisionProgram.assignments {initial with pc:=0} rfl
  let rawDouble:=NLARootAdoptionPrecisionProgram.doubleState
    (NLALocalIterationImplicitReference.prepared initial)
  obtain ⟨heDouble,hhDouble,hBitsDouble,hmDouble,hrDouble⟩:=
    NLARootAdoptionPrecisionProgram.double_correct
      (NLALocalIterationImplicitReference.prepared initial) rfl
  obtain ⟨tr,root,heRoot,hhRoot,hpcRoot,hRoot,hClockRoot⟩:=
    NLALocalIterationImplicitReference.charpolyRootProgram_correct
      (NLARootAdoptionPrecisionProgram.prepared initial) rfl
      (NLARootAdoptionPrecisionProgram.prepared_stored initial hGeometry)
  let ticks:=13+1+(1+1+(tr+1+0))
  have hTrace : ChainExecution sources initial ticks root :=
    .cons _ _ initial rawReady root 13 (1+1+(tr+1+0)) heReady hhReady
      (.cons _ _ rawReady rawDouble root 1 (tr+1+0) heDouble hhDouble
        (.cons _ [] rawDouble root root tr 0 heRoot hhRoot (.nil root)))
  have he:=NLARootChargedChainEndpoint.chain_executes sources size (by simp [sources])
    initial root ticks hp hTrace
  let final : MachineState:={root with pc:=size}
  have hFinal : Result (NLARootAdoptionPrecisionProgram.prepared initial) final :=
    NLALocalIterationImplicitReference.result_output_pc hRoot size
  refine ⟨ticks,final,he,program_halted final rfl,rfl,hFinal,?_,?_⟩
  · exact hFinal.precision.trans (NLARootAdoptionPrecisionProgram.prepared_bits initial)
  · dsimp only [ticks,timeBudget]
    push_cast
    linarith

theorem rootProgram_matched_for_adoption (initial : MachineState) (hp : initial.pc=0)
    (hGeometry : Geometry initial) (p : Parameters)
    (hn : initial.indices 0=p.n) (hL : initial.indices 91010=p.L) :
    ∃ ticks final,execute rootProgram ticks initial=some final ∧ Halted rootProgram final ∧
      final.pc=size ∧ Result (NLARootAdoptionPrecisionProgram.prepared initial) final ∧
      final.indices 4500=2*NLALocalIterationRootPrecisionProgram.requestedBits p.n p.L ∧
      (ticks:ℝ) ≤ timeBudget initial ∧
      ∃ μ : Fin (order initial) → ℂ,
        (currentMatrix initial).charpoly=∏ i,(Polynomial.X-Polynomial.C (μ i)) ∧
        (∀ i,‖μ i‖ ≤ 2) ∧
        ∀ i,‖NLAPolynomialDegree.readComplex final.memory (final.indices 96081) i.val-μ i‖ ≤
          eta p*(((2:ℝ)^NLALocalIterationRootPrecisionProgram.exponent p.n p.L)⁻¹)^(100*p.n) := by
  obtain ⟨ticks,final,he,hh,hpc,hResult,hBits,hClock⟩:=rootProgram_correct initial hp hGeometry
  have hOrder : order initial=p.n := hn
  obtain ⟨μ,hFactor,hNorm,hError⟩:=hResult.matched_implicit_roots
    (NLARootAdoptionPrecisionProgram.prepared_stored initial hGeometry)
  have hComputed : bits (NLARootAdoptionPrecisionProgram.prepared initial)=
      2*NLALocalIterationRootPrecisionProgram.requestedBits p.n p.L := by
    rw [NLARootAdoptionPrecisionProgram.prepared_bits,hOrder,hL]
  have hMargin:=NLARootInitialAdoptionPrecision.doubled_matching_for_adoption p
    (bits (NLARootAdoptionPrecisionProgram.prepared initial)) (le_of_eq hComputed.symm)
  have hSmall : 8*(order initial:ℝ)*
      ((2:ℝ)^order initial*(1/2:ℝ)^bits (NLARootAdoptionPrecisionProgram.prepared initial))^
        ((order initial:ℝ)⁻¹) ≤
      eta p*(((2:ℝ)^NLALocalIterationRootPrecisionProgram.exponent p.n p.L)⁻¹)^(100*p.n) := by
    simpa only [hOrder] using hMargin
  refine ⟨ticks,final,he,hh,hpc,hResult,?_,hClock,μ,?_,hNorm,?_⟩
  · simpa only [hOrder,hL] using hBits
  · exact hFactor
  · intro i
    exact (hError i).trans hSmall

theorem rootProgram_matched_for_paper_adoption (initial : MachineState) (hp : initial.pc=0)
    (hGeometry : Geometry initial) (p : Parameters)
    (hn : initial.indices 0=p.n) (hL : initial.indices 91010=p.L) :
    ∃ ticks final,execute rootProgram ticks initial=some final ∧ Halted rootProgram final ∧
      final.pc=size ∧ Result (NLARootAdoptionPrecisionProgram.prepared initial) final ∧
      final.indices 4500=2*NLALocalIterationRootPrecisionProgram.requestedBits p.n p.L ∧
      (ticks:ℝ) ≤ timeBudget initial ∧
      ∃ μ : Fin (order initial) → ℂ,
        (currentMatrix initial).charpoly=∏ i,(Polynomial.X-Polynomial.C (μ i)) ∧
        (∀ i,‖μ i‖ ≤ 2) ∧
        ∀ i,‖NLAPolynomialDegree.readComplex final.memory (final.indices 96081) i.val-μ i‖ ≤
          eta p*((H p)⁻¹)^(100*p.n) := by
  obtain ⟨ticks,final,he,hh,hpc,hResult,hBits,hClock⟩:=rootProgram_correct initial hp hGeometry
  have hOrder : order initial=p.n := hn
  obtain ⟨μ,hFactor,hNorm,hError⟩:=hResult.matched_implicit_roots
    (NLARootAdoptionPrecisionProgram.prepared_stored initial hGeometry)
  have hComputed : bits (NLARootAdoptionPrecisionProgram.prepared initial)=
      2*NLALocalIterationRootPrecisionProgram.requestedBits p.n p.L := by
    rw [NLARootAdoptionPrecisionProgram.prepared_bits,hOrder,hL]
  have hMargin:=NLARootInitialAdoptionPrecision.doubled_matching_for_paper_adoption p
    (bits (NLARootAdoptionPrecisionProgram.prepared initial)) (le_of_eq hComputed.symm)
  have hSmall : 8*(order initial:ℝ)*
      ((2:ℝ)^order initial*(1/2:ℝ)^bits (NLARootAdoptionPrecisionProgram.prepared initial))^
        ((order initial:ℝ)⁻¹) ≤
      eta p*((H p)⁻¹)^(100*p.n) := by
    simpa only [hOrder] using hMargin
  refine ⟨ticks,final,he,hh,hpc,hResult,?_,hClock,μ,?_,hNorm,?_⟩
  · simpa only [hOrder,hL] using hBits
  · exact hFactor
  · intro i
    exact (hError i).trans hSmall

end NLARootAdoptionRoot
end
