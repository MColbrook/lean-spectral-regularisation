module

/- Strengthened top-prefix count corollary; prior unchanged proofs receive no repeated credit. -/
public import SpectralRegularisation.Implementation.BrentKungDiscriminantDispatchWork
public import SpectralRegularisation.Implementation.BrentKungDiscriminantReductionCountsWork

@[expose] public section
noncomputable section
namespace NLABrentKungDiscriminantReductionBound
open DeterministicSpectralRegularisation NLANaturalIndexCode Polynomial NLAPolynomialDegree
  NLAExternalUniformMatrixBackend NLABrentKungDiscriminantProgram NLABrentKungDiscriminantSetup

/-- The first phase of the complete discriminant code derives all four
polynomial tables from ordinary original coefficients. -/
theorem reduction_phase_with_counts (backend : UniformBackend) (n psrc qsrc B : ℕ)
 (p q : Polynomial ℂ) (hp : p.Monic) (hDegree : p.natDegree=n)
 (hStrict : q.natDegree<p.natDegree)
 (initial : MachineState) (hpc : initial.pc=0) (hInputs : Inputs n psrc qsrc B initial)
 (hPBefore : psrc+2*(n+1)≤B) (hQBefore : qsrc+2*(n+1)≤B)
 (hPW : ∀ i<n+1,readComplex initial.memory psrc i=p.coeff i)
 (hQW : ∀ i<n+1,readComplex initial.memory qsrc i=q.coeff i) :
 ∃ ticks final,execute (discriminantProgram backend 7) ticks initial=some final ∧
 final.pc=address backend 7 2 ∧ Inputs n psrc qsrc B final ∧
 NLABrentKungPencilReductionCritical.FactorTables n psrc qsrc B p q final ∧
 final.indices 33102<2*(n+1) ∧ final.indices 33104<2*(n+1) ∧
 final.indices 33106≤8*(n+1)+1 ∧
 (∀ x,x<B ∨ final.indices 33108≤x → final.memory x=initial.memory x) ∧
 (∀ r,34600≤r → final.indices r=initial.indices r) ∧
 (∀ r,70≤r → final.registers r=initial.registers r) ∧
 (ticks:ℝ)≤NLABrentKungPencilReductionExecution.prefixClock 7 n (gcd p q).natDegree+
   (NLABrentKungCriticalProgram.criticalClock (2^7) (final.indices 33102) (final.indices 33104):ℕ)+7 := by
 let args:=prepared backend 7 0 1 reductionAssignments initial
 have hArgsRun:=setup_execution backend 7 0 1 reductionAssignments (by decide) rfl initial
   (by simpa only [address,List.take_zero,List.sum_nil] using hpc)
 have hArgsMem : args.memory=initial.memory:=prepared_memory _ _ _ _ _ _
 have hArgsInput:=reduction_values backend 7 n psrc qsrc B initial hInputs
 obtain ⟨tr,result,heR,hhR,hpR,tables,hNF,hNV,hNW,hm,hi,hr,ht⟩:=
   NLABrentKungDiscriminantReductionCounts.reductionProgram_with_counts 7 n psrc qsrc B (by decide)
     p q hp hDegree hStrict {args with pc:=0} rfl
     ⟨hArgsInput.degreeValue,hArgsInput.pSource,hArgsInput.qSource,hArgsInput.arena⟩ hPBefore hQBefore
     (by simpa only [hArgsMem] using hPW) (by simpa only [hArgsMem] using hQW)
 let final:=callResult backend 7 1 2 result
 have hCall:=execute_call backend 7 1 2 (NLABrentKungPencilReductionProgram.reductionProgram 7)
   (by decide) rfl args result rfl tr heR hhR
 have hOriginalArgs : Inputs n psrc qsrc B args := inputs_of_frame _ _ _ _ _ _ hInputs
   (fun r lo hu=>prepared_index backend 7 0 1 r reductionAssignments initial (by simp [reductionAssignments,destination];omega))
 have hOriginalFinal : Inputs n psrc qsrc B final := inputs_of_frame _ _ _ _ _ _ hOriginalArgs
   (fun r lo hu=>hi r (by omega))
 have hTables : NLABrentKungPencilReductionCritical.FactorTables n psrc qsrc B p q final :=
   NLABrentKungPencilReductionCaller.factorTables_pc n psrc qsrc B (address backend 7 2) p q result tables
 refine ⟨(reductionAssignments.length+1)+(tr+1),final,?_,rfl,hOriginalFinal,hTables,hNF,hNV,hNW,?_,?_,?_,?_⟩
 · rw [execute_add,hArgsRun,Option.bind_some,hCall]
 · intro x hx;exact (hm x hx).trans (congrFun hArgsMem x)
 · intro r hhigh
   exact (hi r (by omega)).trans (prepared_index backend 7 0 1 r reductionAssignments initial (by simp [reductionAssignments,destination];omega))
 · intro r hhigh
   exact (hr r hhigh).trans (congrFun (prepared_registers backend 7 0 1 reductionAssignments initial) r)
 · have ht128 : (tr:ℝ)≤NLABrentKungPencilReductionExecution.prefixClock 7 n (gcd p q).natDegree+
       (NLABrentKungCriticalProgram.criticalClock 128 (result.indices 33102) (result.indices 33104):ℕ) := ht
   change (((5+1)+(tr+1):ℕ):ℝ)≤NLABrentKungPencilReductionExecution.prefixClock 7 n (gcd p q).natDegree+
     (NLABrentKungCriticalProgram.criticalClock 128 (result.indices 33102) (result.indices 33104):ℕ)+7
   push_cast;linarith only [ht128]

end NLABrentKungDiscriminantReductionBound
