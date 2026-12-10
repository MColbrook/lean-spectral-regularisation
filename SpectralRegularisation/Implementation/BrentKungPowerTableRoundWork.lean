module

public import SpectralRegularisation.Implementation.BrentKungPowerTableCacheWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerTableRound
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
  NLABrentKungPowerTableProgram NLABrentKungPowerTableSetup NLABrentKungPowerTableCalls
  NLABrentKungPowerTableData NLABrentKungPowerTableCache NLABrentKungPowerTableAlgebra

theorem round (radix e steps sbase mbase table B j : ℕ) (hk : 2≤radix) (he : 0<e)
    (hj : j<steps) (hTable : table+tableWords e steps≤B)
    (hSource : sbase+2*e≤B) (hModulus : mbase+2*(e+1)≤B)
    (hSourceSep : sbase+2*e≤table ∨ table+tableWords e steps≤sbase)
    (hModulusSep : mbase+2*(e+1)≤table ∨ table+tableWords e steps≤mbase)
    (p M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (hp : p.degree<(e : WithBot ℕ)) (original s : MachineState)
    (hpc : s.pc=address radix 4) (hInv : Invariant radix e steps sbase mbase table B p M original j s) :
    ∃ ticks final,execute (powerTableProgram radix) ticks s=some final ∧
      final.pc=address radix 4 ∧
      Invariant radix e steps sbase mbase table B p M original (j+1) final ∧
      ticks≤NLABrentKungModularProductProgram.productClock radix e+15 := by
  let guarded := guardState radix s
  have hGuard : guarded.pc=address radix 5 := by
    simp only [guarded,guardState,hInv.counter,hInv.stepCount,if_pos hj]
  let args := prepared radix 5 6 productAssignments guarded
  have hArgsTrace : execute (powerTableProgram radix) (productAssignments.length+1) guarded=some args :=
    setup_execution radix 5 6 productAssignments (by decide) rfl guarded hGuard
  have hGuardCache : Cache radix e steps sbase mbase table B j guarded :=
    cache_of_high_frame _ _ _ _ _ _ _ _ s guarded hInv.toCache (fun _ _ => rfl)
  have hArgsCache : Cache radix e steps sbase mbase table B j args := by
    apply prepared_cache _ _ _ _ _ _ _ _ _ _ _ guarded hGuardCache
    intro r hr
    simp [productAssignments,destination]
    omega
  have hArgsMemory : args.memory=s.memory := prepared_memory _ _ _ _ _
  obtain ⟨hE,hLeft,hRight,hMBase,hOut,hWork⟩ := product_values {guarded with pc := 0}
  have hCurrentBefore : rowBase e table j+2*e≤B :=
    (row_span_in_table e steps table j (by omega)).trans hTable
  have hNextBefore : rowBase e table (j+1)+2*e≤B :=
    (row_span_in_table e steps table (j+1) (by omega)).trans hTable
  obtain ⟨tm,product,hProductTrace,hProductPc,hProductWords,hProductMemory,hProductIndices,
      hProductRegisters,hProductClock⟩ :=
    product_trace radix e (rowBase e table j) sbase mbase (rowBase e table (j+1)) B hk he
      hCurrentBefore hSource hModulus hNextBefore (powerResidue M p j) p M hM hDegree
      (powerResidue_support e j M p hM hDegree) hp args rfl
      (hE.trans hInv.degree) (hLeft.trans hInv.current) (hRight.trans hInv.source)
      (hMBase.trans hInv.modulus) (hOut.trans hInv.next) (hWork.trans hInv.workspace)
      (by simpa only [hArgsMemory] using hInv.rowsCorrect j le_rfl)
      (by simpa only [hArgsMemory] using hInv.sourceWords)
      (by simpa only [hArgsMemory] using hInv.modulusWords)
  have hProductCache : Cache radix e steps sbase mbase table B j product :=
    cache_of_high_frame _ _ _ _ _ _ _ _ args product hArgsCache hProductIndices
  let final := prepared radix 7 4 advanceAssignments product
  have hFinalTrace : execute (powerTableProgram radix) (advanceAssignments.length+1) product=some final :=
    setup_execution radix 7 4 advanceAssignments (by decide) rfl product hProductPc
  have hFinalCache : Cache radix e steps sbase mbase table B (j+1) final :=
    advance_cache _ _ _ _ _ _ _ _ product hProductCache
  have hFinalMemory : final.memory=product.memory := prepared_memory _ _ _ _ _
  have hOutputStart : table≤rowBase e table (j+1) := Nat.le_add_right _ _
  have hOutputEnd : rowBase e table (j+1)+2*e≤table+tableWords e steps :=
    row_span_in_table e steps table (j+1) (by omega)
  have hOutsideOutput (x : ℕ) (hx : x<table ∨ table+tableWords e steps≤x) :
      x<rowBase e table (j+1) ∨ rowBase e table (j+1)+2*e≤x := by
    rcases hx with h|h
    · exact Or.inl (h.trans_le hOutputStart)
    · exact Or.inr (hOutputEnd.trans h)
  have hInputWord (source count i : ℕ) (hSep : source+2*count≤table ∨ table+tableWords e steps≤source)
      (hBefore : source+2*count≤B) (hi : i<count) :
      readComplex final.memory source i=readComplex s.memory source i := by
    obtain ⟨hRe,hIm⟩ := source_word_outside_table e steps table source count i hSep hi
    rw [hFinalMemory]
    exact NLAPolynomialPadCopy.readComplex_congr source i
      ((hProductMemory _ (hOutsideOutput _ hRe) (Or.inl (by omega))).trans (congrFun hArgsMemory _))
      ((hProductMemory _ (hOutsideOutput _ hIm) (Or.inl (by omega))).trans (congrFun hArgsMemory _))
  have hRows (r : ℕ) (hr : r≤j+1) (i : ℕ) (hi : i<e) :
      readComplex final.memory (rowBase e table r) i=(powerResidue M p r).coeff i := by
    by_cases hNew : r=j+1
    · subst r
      rw [hFinalMemory]
      exact (hProductWords i hi).trans
        (congrArg (fun f : Polynomial ℂ => f.coeff i) (powerResidue_succ M p j hM.ne_zero))
    · have hrj : r≤j := by omega
      have hOldEnd := row_span_le e table r (j+1) (by omega)
      have hOldBefore := (row_span_in_table e steps table r (by omega)).trans hTable
      have hSame := NLAPolynomialPadCopy.readComplex_congr (rowBase e table r) i
        (hProductMemory _ (Or.inl (by omega)) (Or.inl (by omega)))
        (hProductMemory _ (Or.inl (by omega)) (Or.inl (by omega)))
      rw [hFinalMemory,hSame,hArgsMemory]
      exact hInv.rowsCorrect r hrj i hi
  have hTrace : execute (powerTableProgram radix)
      (1+(productAssignments.length+1)+tm+(advanceAssignments.length+1)) s=some final := by
    rw [execute_add,execute_add,execute_add,guard_execute radix s hpc,Option.bind_some,
      hArgsTrace,Option.bind_some,hProductTrace,Option.bind_some,hFinalTrace]
  refine ⟨_,final,hTrace,rfl,?_,?_⟩
  · refine ⟨hFinalCache,hRows,?_,?_,?_,?_,?_⟩
    · intro i hi
      rw [hInputWord sbase e i hSourceSep hSource hi]
      exact hInv.sourceWords i hi
    · intro i hi
      rw [hInputWord mbase (e+1) i hModulusSep hModulus hi]
      exact hInv.modulusWords i hi
    · intro x hx hw
      rw [hFinalMemory,hProductMemory x (hOutsideOutput x hx) hw,hArgsMemory]
      exact hInv.memoryFrame x hx hw
    · intro r hr
      exact (prepared_index _ _ _ _ _ _ (by simp [advanceAssignments,destination];omega)).trans
        ((hProductIndices r (by omega)).trans
          ((prepared_index _ _ _ _ _ _ (by simp [productAssignments,destination];omega)).trans
            (hInv.indexFrame r hr)))
    · intro r hr
      exact (congrFun (prepared_registers radix 7 4 advanceAssignments product) r).trans
        ((hProductRegisters r hr).trans
          ((congrFun (prepared_registers radix 5 6 productAssignments guarded) r).trans (hInv.realFrame r hr)))
  · simp only [productAssignments,advanceAssignments,List.length_cons,List.length_nil]
    omega

end NLABrentKungPowerTableRound
