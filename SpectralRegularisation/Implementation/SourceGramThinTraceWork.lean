module

public import SpectralRegularisation.Implementation.SourceGramThinProgramWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceGramThinTrace
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLASourceGramThinProgram NLARectangularCropRoot NLAStructuredInverseRawInput
open scoped ComplexConjugate

/-- The source Gram generators use an executed UᴴY, not a supplied product.
Fresh destinations protect the original arrays and the earlier adjoint. -/
theorem thin_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (n w y u adjoint product : ℕ) (s : MachineState) (h : Inputs n w y u adjoint product s)
    (hY : y+2*n*n ≤ adjoint) (hU : u+2*n*w ≤ adjoint)
    (hLater : adjoint+2*w*n ≤ product) :
    ∃ ticks final, ChainExecution (sources scheme) s ticks final ∧ ticks ≤ clock q R n w ∧
      readRect final.memory adjoint w n=(readRect s.memory u n w)ᴴ ∧
      readRect final.memory product w n=(readRect s.memory u n w)ᴴ*readRect s.memory y n n ∧
      Inputs n w y u adjoint product final ∧
      readRect final.memory y n n=readRect s.memory y n n ∧
      readRect final.memory u n w=readRect s.memory u n w ∧
      (∀ x<adjoint, final.memory x=s.memory x) ∧
      (∀ i, 7520 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i=s.registers i) := by
  have h0 : Inputs n w y u adjoint product {s with pc:=0} :=
    ⟨h.order,h.width,h.y_eq,h.u_eq,h.adjoint_eq,h.product_eq⟩
  let firstReady := run adjointArguments {s with pc:=0}
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct adjointArguments {s with pc:=0} rfl
  obtain ⟨hFirstArgs,hZeroReady⟩ := adjoint_arguments_inputs n w y u adjoint product {s with pc:=0} h0
  have hOwnReady := adjoint_arguments_input_frame n w y u adjoint product {s with pc:=0} h0
  obtain ⟨tFirst,first,heFirst,hhFirst,hpFirst,htFirst,hAdjoint,hFirstLow,hmFirst,hiFirst,hrFirst⟩ :=
    NLARectangularTransposeRoot.transposeProgram_correct n w u adjoint {firstReady with pc:=0} rfl
      ⟨hFirstArgs.rows_eq,hFirstArgs.cols_eq,hFirstArgs.source_eq,hFirstArgs.output_eq⟩
  have hFirstInputs : Inputs n w y u adjoint product first :=
    input_transfer n w y u adjoint product hOwnReady (by intro i hlo hhi;exact hiFirst i (by omega))
  have hZeroFirst : first.indices 7510=0 := (hiFirst 7510 (by decide)).trans hZeroReady
  have hPrefixFirst (x : ℕ) (hx : x<adjoint) : first.memory x=s.memory x := by
    have hFresh : adjoint ≤ NLARectangularConjugateTranspose.freshBase n w u adjoint := by
      dsimp [NLARectangularConjugateTranspose.freshBase];omega
    exact (hmFirst x (Or.inl hx) (Or.inl (by omega))).trans
      (congrFun (run_memory adjointArguments {s with pc:=0}) x)
  have hYFirst : readRect first.memory y n n=readRect s.memory y n n :=
    readRect_prefix s.memory first.memory y n n adjoint hY hPrefixFirst
  have hAdjointFirst : readRect first.memory adjoint w n=(readRect s.memory u n w)ᴴ := by
    simpa only [firstReady,run_memory] using hAdjoint
  let lastReady := run productArguments {first with pc:=0}
  obtain ⟨heLastArgs,hhLastArgs,hpLastArgs⟩ := program_correct productArguments {first with pc:=0} rfl
  have hFirst0 : Inputs n w y u adjoint product {first with pc:=0} :=
    ⟨hFirstInputs.order,hFirstInputs.width,hFirstInputs.y_eq,hFirstInputs.u_eq,
      hFirstInputs.adjoint_eq,hFirstInputs.product_eq⟩
  have hLastArgs := product_arguments_inputs n w y u adjoint product {first with pc:=0} hFirst0 hZeroFirst
  obtain ⟨tLast,final,heLast,hhLast,hpLast,htLast,hProduct,hLastLow,hmLast,hiLast,hrLast⟩ :=
    NLASkinnyDenseRoot.skinnyDenseProgram_correct scheme hq n w y adjoint product {lastReady with pc:=0} rfl
      ⟨hLastArgs.n_eq,hLastArgs.w_eq,hLastArgs.left_eq,hLastArgs.right_eq,hLastArgs.output_eq⟩
  have hPrefixLast (x : ℕ) (hx : x<product) : final.memory x=first.memory x := by
    have hFresh : product ≤ NLASkinnyDenseProgram.freshBase n w y adjoint product := by
      dsimp [NLASkinnyDenseProgram.freshBase];omega
    exact (hmLast x (Or.inl hx) (Or.inl (by omega))).trans
      (congrFun (run_memory productArguments {first with pc:=0}) x)
  have hAdjointFinal : readRect final.memory adjoint w n=(readRect s.memory u n w)ᴴ := by
    rw [readRect_prefix first.memory final.memory adjoint w n product hLater hPrefixLast,hAdjointFirst]
  have hProductFinal : readRect final.memory product w n=
      (readRect s.memory u n w)ᴴ*readRect s.memory y n n := by
    have hh : readRect final.memory product w n=readRect first.memory adjoint w n*readRect first.memory y n n := by
      simpa only [lastReady,run_memory] using hProduct
    rwa [hAdjointFirst,hYFirst] at hh
  have hTail := ChainExecution.cons (NLASkinnyDenseProgram.skinnyDenseProgram scheme) []
    lastReady final final tLast 0 heLast hhLast (ChainExecution.nil final)
  have hLastArgsTail := ChainExecution.cons (program productArguments) _ first lastReady final 5 _ heLastArgs hhLastArgs hTail
  have hFirstTail := ChainExecution.cons NLARectangularConjugateTranspose.transposeProgram _
    firstReady first final tFirst _ heFirst hhFirst hLastArgsTail
  have hAll := ChainExecution.cons (program adjointArguments) _ s firstReady final 5 _ heArgs hhArgs hFirstTail
  have hIndices (i : ℕ) (hi : 7520 ≤ i) : final.indices i=s.indices i := by
    calc final.indices i=lastReady.indices i := hiLast i (by omega)
         _=first.indices i := product_arguments_frame {first with pc:=0} i (by omega)
         _=firstReady.indices i := hiFirst i (by omega)
         _=s.indices i := adjoint_arguments_frame {s with pc:=0} i hi
  have hInputFinal : Inputs n w y u adjoint product final :=
    input_transfer n w y u adjoint product hFirstInputs (by
      intro i hlo hhi
      exact (hiLast i (by omega)).trans (product_arguments_frame {first with pc:=0} i (by omega)))
  have hPrefixFinal (x : ℕ) (hx : x<adjoint) : final.memory x=s.memory x :=
    (hPrefixLast x (by omega)).trans (hPrefixFirst x hx)
  refine ⟨tFirst+tLast+14,final,?_,?_,hAdjointFinal,hProductFinal,hInputFinal,
    readRect_prefix s.memory final.memory y n n adjoint hY hPrefixFinal,
    readRect_prefix s.memory final.memory u n w adjoint hU hPrefixFinal,hPrefixFinal,hIndices,?_⟩
  · convert hAll using 1 <;> first | rfl | omega
  · dsimp [clock];omega
  · intro i hi
    calc final.registers i=lastReady.registers i := hrLast i hi
         _=first.registers i := congrFun (run_reals productArguments {first with pc:=0}) i
         _=firstReady.registers i := hrFirst i hi
         _=s.registers i := congrFun (run_reals adjointArguments {s with pc:=0}) i

end NLASourceGramThinTrace
