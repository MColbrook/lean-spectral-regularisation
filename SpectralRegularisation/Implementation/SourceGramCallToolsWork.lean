module

public import SpectralRegularisation.Implementation.SourceGramSetupWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceGramCallTools
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLASourceGramLayout NLASourceGramAllocation NLASourceGramProgram NLASourceGramSetup
  NLARectangularCropRoot
open scoped ComplexConjugate

theorem reset_cache (n w y u v anchor : ℕ) (s : MachineState)
    (h : Caches n w y u v anchor s) : Caches n w y u v anchor {s with pc:=0} :=
  cache_transfer n w y u v anchor h (by intro i hi;rfl)

/-- Both the index setup and its call/return transfer are counted. This
lemma consumes an actual subroutine execution, not a cost assumption. -/
theorem pair_trace (args : List Assignment) (body : Program) (s result : MachineState) (t : ℕ)
    (he : execute body t {run args {s with pc:=0} with pc:=0}=some result)
    (hh : Halted body result) :
    ChainExecution [program args,body] s (args.length+t+2) result := by
  obtain ⟨heArgs,hhArgs,_⟩ := program_correct args {s with pc:=0} rfl
  have hBody := ChainExecution.cons body [] (run args {s with pc:=0}) result result t 0
    he hh (ChainExecution.nil result)
  have hAll := ChainExecution.cons (program args) [body] s (run args {s with pc:=0}) result
    args.length (t+1) heArgs hhArgs hBody
  convert hAll using 1 <;> first | rfl | omega

theorem ready_cache (args : List Assignment) (ha : args∈argumentLists)
    (n w y u v anchor : ℕ) (s : MachineState) (h : Caches n w y u v anchor s) :
    Caches n w y u v anchor {run args {s with pc:=0} with pc:=0} :=
  reset_cache n w y u v anchor _ (arguments_cache args ha _ _ _ _ _ _ _ (reset_cache _ _ _ _ _ _ s h))

theorem pair_cache (args : List Assignment) (ha : args∈argumentLists)
    (n w y u v anchor : ℕ) (s result : MachineState) (h : Caches n w y u v anchor s)
    (hi : ∀ i, 8000 ≤ i → result.indices i=(run args {s with pc:=0}).indices i) :
    Caches n w y u v anchor result :=
  cache_transfer _ _ _ _ _ _ (arguments_cache args ha _ _ _ _ _ _ _ (reset_cache _ _ _ _ _ _ s h)) hi

theorem pair_index_frame (args : List Assignment) (ha : args∈argumentLists)
    (s result : MachineState)
    (hi : ∀ i, 8050 ≤ i → result.indices i=(run args {s with pc:=0}).indices i) :
    ∀ i, 8050 ≤ i → result.indices i=s.indices i := by
  intro i hBound
  exact (hi i hBound).trans (arguments_frame args ha {s with pc:=0} i (by omega))

theorem pair_real_frame (args : List Assignment) (s result : MachineState)
    (hr : ∀ i, 10 ≤ i → result.registers i=(run args {s with pc:=0}).registers i) :
    ∀ i, 10 ≤ i → result.registers i=s.registers i := by
  intro i hBound
  exact (hr i hBound).trans (congrFun (run_reals args {s with pc:=0}) i)

theorem pair_prefix (args : List Assignment) (s result : MachineState) (limit : ℕ)
    (hm : ∀ x<limit, result.memory x=(run args {s with pc:=0}).memory x) :
    ∀ x<limit, result.memory x=s.memory x := by
  intro x hx
  exact (hm x hx).trans (congrFun (run_memory args {s with pc:=0}) x)

/-- Actual transpose call including its concrete ordinary-index argument
program. The source and output may alias; earlier filled prefixes survive. -/
theorem transpose_call (args : List Assignment) (ha : args∈argumentLists)
    (n w y u v anchor rows cols source output : ℕ) (s : MachineState)
    (h : Caches n w y u v anchor s)
    (hInput : NLARectangularConjugateTranspose.Inputs rows cols source output
      (run args {s with pc:=0})) :
    ∃ ticks final, ChainExecution [program args,NLARectangularConjugateTranspose.transposeProgram] s ticks final ∧
      ticks ≤ 80*(rows+cols+1)^2+args.length+2 ∧
      readRect final.memory output cols rows=(readRect s.memory source rows cols)ᴴ ∧
      Caches n w y u v anchor final ∧
      (∀ x<output, final.memory x=s.memory x) ∧
      (∀ i, 8050 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨t,final,he,hh,_,ht,hValue,_,hm,hi,hr⟩ :=
    NLARectangularTransposeRoot.transposeProgram_correct rows cols source output
      {run args {s with pc:=0} with pc:=0} rfl
      ⟨hInput.rows_eq,hInput.cols_eq,hInput.source_eq,hInput.output_eq⟩
  have hFresh : output ≤ NLARectangularConjugateTranspose.freshBase rows cols source output := by
    dsimp [NLARectangularConjugateTranspose.freshBase];omega
  refine ⟨args.length+t+2,final,pair_trace args _ s final t he hh,by omega,?_,
    pair_cache args ha _ _ _ _ _ _ s final h (by intro i hi';exact hi i (by omega)),
    pair_prefix args s final output (by intro x hx;exact hm x (Or.inl hx) (Or.inl (by omega))),
    pair_index_frame args ha s final (by intro i hi';exact hi i (by omega)),
    pair_real_frame args s final (by intro i hi';exact hr i (by omega))⟩
  simpa only [run_memory] using hValue

/-- Actual two-row-block copy, with all argument writes and call transfers. -/
theorem stack_call (args : List Assignment) (ha : args∈argumentLists)
    (n w y u v anchor rows cols left right output : ℕ) (s : MachineState)
    (h : Caches n w y u v anchor s)
    (hInput : NLASourceRowStackProgram.Inputs rows cols left right output (run args {s with pc:=0}))
    (hLeft : left+2*rows*cols ≤ output) (hRight : right+2*rows*cols ≤ output) :
    ∃ ticks final, ChainExecution [program args,NLASourceRowStackProgram.stackProgram] s ticks final ∧
      ticks ≤ 24*rows*cols+28+args.length+2 ∧
      readRect final.memory output (rows+rows) cols=
        NLASourceStructuredGramAlgebra.stackRows (readRect s.memory left rows cols) (readRect s.memory right rows cols) ∧
      Caches n w y u v anchor final ∧
      (∀ x<output, final.memory x=s.memory x) ∧
      (∀ i, 8050 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨t,final,he,hh,_,ht,hValue,_,hm,hi,hr⟩ :=
    NLASourceRowStackRoot.stackProgram_correct rows cols left right output
      {run args {s with pc:=0} with pc:=0} rfl
      ⟨hInput.rows_eq,hInput.cols_eq,hInput.left_eq,hInput.right_eq,hInput.output_eq⟩ hLeft hRight
  refine ⟨args.length+t+2,final,pair_trace args _ s final t he hh,by omega,?_,
    pair_cache args ha _ _ _ _ _ _ s final h (by intro i hi';exact hi i (by omega)),
    pair_prefix args s final output (by intro x hx;exact hm x (Or.inl hx)),
    pair_index_frame args ha s final (by intro i hi';exact hi i (by omega)),
    pair_real_frame args s final (by intro i hi';exact hr i (by omega))⟩
  simpa only [run_memory] using hValue

end NLASourceGramCallTools
