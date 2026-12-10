module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdRawFrontAllocationWork

@[expose] public section

/-! Whole actual HGCD frontend from raw ordinary coefficient arrays. The
computed allocation gap is not cleared. No normalized count, room bound,
prepared transform, local cost certificate or recursive trace is supplied. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialHalfGcdRawFrontExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial
open NLAPolynomialHalfGcdRawFrontProgram NLAPolynomialHalfGcdRawFrontSetup
open NLAPolynomialHalfGcdRawFrontScan NLAPolynomialHalfGcdRawFrontAllocation
open NLAPolynomialHalfGcdAlgebra NLAPolynomialBalancedHalfGcd NLAPolynomialResultantPrefix
open NLAPolynomialHalfGcdProductGrowth NLAPolynomialHalfGcdNodeGrowth
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAResultantScalarFactorMachine (word)

structure FrontOutput (power N M arena : ℕ) (f g : Polynomial ℂ)
    (initial final : MachineState) : Prop where
  pc : final.pc = address (2^power) 9
  count_positive : 0 < final.indices 0
  count_bound : final.indices 0 ≤ f.natDegree+1
  transform_words : TransformWords final.memory (final.indices 15) (final.indices 0)
    (partialTransform ((f.natDegree+1)/2) f g)
  transform_support : ∀ r < 4,(NLAPolynomialMatrixJoin.entry
    (partialTransform ((f.natDegree+1)/2) f g) r).degree < (final.indices 0 : WithBot ℕ)
  degree_first : final.indices 16 = (act (partialTransform ((f.natDegree+1)/2) f g) f g).1.natDegree
  leading_first : word final 50 51 = (act (partialTransform ((f.natDegree+1)/2) f g) f g).1.leadingCoeff
  weight : word final 48 49 = prefixWeight ((f.natDegree+1)/2) f g
  determinant : determinant (partialTransform ((f.natDegree+1)/2) f g) = C (word final 52 53)
  determinant_sign : word final 52 53 = (-1:ℂ)^(final.indices 1621)
  parity_bound : final.indices 1621 ≤ 1
  discovered_first : final.indices 18 = f.natDegree+1
  discovered_second : final.indices 19 = if g = 0 then 0 else g.natDegree+1
  workspace_end : final.indices 17 = arena+allocatedBound (2^power) N M f+39*(f.natDegree+1)
  memory : ∀ x,x < arena ∨ final.indices 17 ≤ x → final.memory x = initial.memory x
  high_indices : ∀ i,2050 ≤ i → final.indices i = initial.indices i
  high_registers : ∀ i,54 ≤ i → final.registers i = initial.registers i

theorem frontend_correct (power N M sourceF sourceG arena : ℕ) (hPower : 0 < power)
    (f g : Polynomial ℂ) (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hNonzero : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree)
    (initial : MachineState) (hpc : initial.pc = 0)
    (hN : initial.indices 2000 = N) (hM : initial.indices 2001 = M)
    (hF : initial.indices 2002 = sourceF) (hG : initial.indices 2003 = sourceG)
    (hA : initial.indices 2004 = arena)
    (hFBefore : sourceF+2*N ≤ arena) (hGBefore : sourceG+2*M ≤ arena)
    (hFWords : ∀ i < N,NLAPolynomialDegree.readComplex initial.memory sourceF i = f.coeff i)
    (hGWords : ∀ i < M,NLAPolynomialDegree.readComplex initial.memory sourceG i = g.coeff i) :
    ∃ ticks final,execute (frontendProgram (2^power)) ticks initial = some final ∧
      Halted (frontendProgram (2^power)) final ∧ FrontOutput power N M arena f g initial final ∧
      (ticks:ℝ) ≤ rateConstant power*(logWidth (allocatedBound (2^power) N M f) (f.natDegree+1))^2*
        ((f.natDegree+1:ℕ):ℝ)^exponent power+31*(N+M)+182 := by
  let radix := 2^power
  obtain ⟨ts,s,es,scan,cs⟩ := scan_prefix radix N M sourceF sourceG arena f g hf hg hNonzero hOrder
    initial hpc hN hM hF hG hA hFBefore hGBefore hFWords hGWords
  let a := prepared radix 6 7 (allocationAssignments radix) s
  obtain ⟨ea,input,cursor,cacheF,cacheG,endA,memA,regA,highA⟩ :=
    allocate_inputs radix N M arena f g initial s scan hN hM hA hNonzero hOrder
  obtain ⟨tn,done,last,run,er,hr,_,memR,regR,ixR,costR⟩ :=
    NLAPolynomialHalfGcdFastBoundary.fast_top_halted power (allocatedBound radix N M f) hPower f g
      {a with pc := 0} input cursor
  let returned := callResult radix 7 8 last
  have ereturn : execute (frontendProgram radix) (tn+2+1) a = some returned :=
    execute_call radix 7 8 (NLAPolynomialHalfGcdProgram.rootProgram radix) (by decide) rfl a last rfl (tn+2) er hr
  have returned_index (i : ℕ) (hi : i ≠ 1550) : returned.indices i = done.indices i := ixR i hi
  have returned_memory : returned.memory = done.memory := memR
  have returned_registers : returned.registers = done.registers := regR
  have rootHigh (i : ℕ) (hi : 1700 ≤ i) : returned.indices i = a.indices i :=
    (returned_index i (by omega)).trans (run.index_frame i hi)
  have zeroS : s.indices 2005 = 0 := (scan.high_indices _ (by decide)).trans
    (by simpa using (initial_values initial).2.2.2.2.2.1)
  have zeroA : a.indices 2005 = 0 := by
    apply Eq.trans (prepared_index radix 6 7 (allocationAssignments radix) s 2005 ?_) zeroS
    simp [allocationAssignments,destination]
  have zeroR : returned.indices 2005 = 0 := (rootHigh _ (by decide)).trans zeroA
  let final := prepared radix 8 9 finishAssignments returned
  have ef : execute (frontendProgram radix) 7 returned = some final :=
    setup_execution radix 8 9 finishAssignments (by decide) rfl returned rfl
  obtain ⟨countF,ptrF,degreeF,endF,nF,mF⟩ := finish_values {returned with pc := 0} zeroR
  have final_index (i : ℕ) (hi : ∀ x ∈ finishAssignments,i ≠ destination x) :
      final.indices i = returned.indices i := prepared_index radix 8 9 finishAssignments returned i hi
  have final_memory : final.memory = done.memory := (prepared_memory _ _ _ _ _).trans returned_memory
  have final_registers : final.registers = done.registers := (prepared_registers _ _ _ _ _).trans returned_registers
  have count : final.indices 0 = done.indices 1609 := countF.trans (returned_index _ (by decide))
  have baseA : a.indices 1600 = arena := by
    apply Eq.trans (prepared_index radix 6 7 (allocationAssignments radix) s 1600 ?_) scan.arena_base
    simp [allocationAssignments,destination]
  have baseD : done.indices 1600 = arena := run.completed.arena.trans baseA
  have pointer : final.indices 15 = arena+done.indices 1608 := by
    apply ptrF.trans
    rw [returned_index _ (by decide),returned_index _ (by decide),baseD]
  have parity : final.indices 1621 = done.indices 1621 := by
    apply Eq.trans (final_index _ ?_) (returned_index _ (by decide))
    simp [finishAssignments,destination]
  have outputEnd : final.indices 17 = arena+allocatedBound radix N M f+39*(f.natDegree+1) :=
    endF.trans ((rootHigh _ (by decide)).trans endA)
  have stackA : a.indices 1605 = arena+allocatedBound radix N M f := by
    obtain ⟨_,_,_,_,_,_,stack,_,_,_,_,_,_⟩ := allocation_values radix {s with pc := 0} zeroS
    have highBase : s.indices 2004 = arena := (scan.high_indices _ (by decide)).trans
      ((initial_values initial).2.2.2.2.1.trans hA)
    have highFront : s.indices 2010 = 2*(N+M) := (scan.high_indices _ (by decide)).trans
      (by simpa only [hN,hM] using (initial_values initial).2.2.2.2.2.2.2.2.2.2.1)
    exact stack.trans (by rw [highBase,highFront,scan.first_count];rfl)
  have outsideMemory (x : ℕ) (hx : x < arena ∨ final.indices 17 ≤ x) :
      final.memory x = initial.memory x := by
    rw [final_memory]
    have arenaBound : arena+done.indices 1601 ≤ arena+allocatedBound radix N M f := by
      simpa only [baseA,stackA] using run.arena_bound
    have mem := run.memory_frame x (by
      change x < a.indices 1600+a.indices 1601 ∨ a.indices 1600+done.indices 1601 ≤ x
      rw [baseA,outputEnd] at *
      omega) (by
      change x < a.indices 1605+a.indices 1590 ∨ a.indices 1605+a.indices 1590+39*(f.natDegree+1) ≤ x
      rw [stackA,cursor]
      rw [outputEnd] at hx
      omega)
    rw [mem,memA]
    apply scan.memory x
    rw [outputEnd] at hx
    simp only [allocatedBound] at hx
    omega
  have out : FrontOutput power N M arena f g initial final := {
    pc := rfl,count_positive := by rw [count];exact run.completed.count_positive,
    count_bound := by rw [count];exact run.completed.count_le_rank,
    transform_words := by rw [final_memory,pointer,count];simpa only [baseA] using run.completed.matrix_words,
    transform_support := by rw [count];exact run.completed.matrix_support,
    degree_first := degreeF.trans ((returned_index _ (by decide)).trans run.completed.first_degree),
    leading_first := by simpa only [word,final_registers] using run.completed.first_leading,
    weight := by simpa only [word,final_registers] using run.completed.weight,
    determinant := by simpa only [word,final_registers] using run.completed.determinant,
    determinant_sign := by simpa only [word,final_registers,parity] using run.completed.determinant_sign,
    parity_bound := by rw [parity];exact run.completed.parity_bound,
    discovered_first := nF.trans ((rootHigh _ (by decide)).trans cacheF),
    discovered_second := mF.trans ((rootHigh _ (by decide)).trans cacheG),
    workspace_end := outputEnd,memory := outsideMemory,
    high_indices := by
      intro i hi
      rw [final_index i (by simp [finishAssignments,destination];omega),rootHigh i (by omega),highA i hi,
        scan.high_indices i (by omega)]
      apply run_index_outside
      simp [initialAssignments,destination]
      omega,
    high_registers := by
      intro i hi
      rw [final_registers,run.register_frame i hi,regA]
      exact scan.high_registers i (by omega) }
  have esa := NLAScalarTrialSelector.execute_trans _ ts 12 initial s a es ea
  have esar := NLAScalarTrialSelector.execute_trans _ (ts+12) (tn+2+1) initial a returned esa ereturn
  have all := NLAScalarTrialSelector.execute_trans _ (ts+12+(tn+2+1)) 7 initial returned final esar ef
  refine ⟨ts+12+(tn+2+1)+7,final,all,root_halted radix final rfl,out,?_⟩
  have castCS : (ts:ℝ) ≤ 31*((N:ℝ)+M)+160 := by exact_mod_cast cs
  push_cast at costR ⊢
  linarith

end NLAPolynomialHalfGcdRawFrontExecution
end
