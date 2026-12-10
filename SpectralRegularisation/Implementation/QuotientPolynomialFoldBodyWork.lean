module

public import SpectralRegularisation.Implementation.QuotientPolynomialFoldEffectsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientPolynomialFoldBody
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAQuotientPolynomialFoldProgram NLAQuotientPolynomialFoldCalls
open NLAQuotientPolynomialFoldCached NLAQuotientPolynomialFoldInvariant
open NLAQuotientPolynomialFoldEffects

theorem body_execution (L D source output q : ℕ) (initial s : MachineState)
    (hp : s.pc=address 2) (hq : q<L)
    (hsep : source+4*L*D ≤ output ∨ output+2*L*D ≤ source)
    (h : RunInvariant L D source output initial q s) :
    ∃ticks final,execute foldProgram ticks s=some final ∧ ticks ≤ 18*D+16 ∧
      final.pc=address 5 ∧ final.indices 67104=q ∧ final.indices 67100=L ∧ final.indices 67191=1 ∧
      RunInvariant L D source output initial (q+1)
        (countedLoopBump final 67104 67191 (address 1)) := by
  let ready:=prepared 2 3 rowAssignments s
  have hRow:=row_prepared L D source output q s h.cached
  have hcReady : Cached L D source output q ready :=
    cached_transfer _ _ _ _ _ (run rowAssignments s) ready hRow.1
      (fun i _=>congrFun (prepared_indices 2 3 rowAssignments s) i)
  have hReady : RunInvariant L D source output initial q ready := by
    apply invariant_transfer _ _ _ _ _ initial s ready h hcReady
    · exact prepared_memory 2 3 rowAssignments s
    · intro i hi
      rw [prepared_indices]
      exact assignments_high rowAssignments (Or.inr (Or.inl rfl)) s i hi
    · intro i _
      exact congrFun (prepared_reals 2 3 rowAssignments s) i
  have hReadyData : ready.indices 0=2*D ∧ ready.indices 15=source+q*(4*D) ∧
      ready.indices 16=source+q*(4*D)+2*D ∧ ready.indices 17=output+q*(2*D) := by
    simpa only [ready,prepared_indices] using hRow.2
  have hSep:=row_separated L D source output q hq hsep
  obtain ⟨ticks,z,he,hh,_hpc,ht,hv,hf,_hcount,hi,hr⟩:=
    NLARealWordSubtract.subtractProgram_correct (2*D) (source+q*(4*D)) (source+q*(4*D)+2*D)
      (output+q*(2*D)) {ready with pc:=0} rfl hReadyData.1 hReadyData.2.1 hReadyData.2.2.1
        hReadyData.2.2.2 hSep.1 hSep.2
  let copied:=callResult 3 4 z
  have eReady : execute foldProgram 5 s=some ready :=
    NLAQuotientPolynomialFoldCalls.setup_execution 2 3 rowAssignments (by decide) rfl s hp
  have eCopy : execute foldProgram (ticks+1) ready=some copied :=
    execute_call 3 4 NLARealWordSubtract.subtractProgram (by decide) rfl ready z rfl ticks he hh
  have hcCopy : Cached L D source output q copied :=
    cached_transfer _ _ _ _ _ ready copied hcReady (fun i hii=>hi i (by omega))
  have hValues : ∀r,r<q+1 → ∀i,i<D →
      readComplex copied.memory output (r*D+i)=foldedValue D source initial.memory r i := by
    apply subtracted_row_values L D source output q initial ready copied hReady hq hsep
    · intro i hii
      change readComplex z.memory (output+q*(2*D)) i=
        readComplex ready.memory (source+q*(4*D)) i-readComplex ready.memory (source+q*(4*D)+2*D) i
      exact complex_subtraction D (source+q*(4*D)) (source+q*(4*D)+2*D)
        (output+q*(2*D)) {ready with pc:=0} z hv i hii
    · exact hf
  have hMemory : ∀x,x<output ∨ output+2*L*D ≤ x → copied.memory x=initial.memory x :=
    subtracted_row_frame L D output q initial ready copied hq hReady.memoryFrame hf
  let final:=prepared 4 5 advanceAssignments copied
  have eFinal : execute foldProgram 3 copied=some final :=
    NLAQuotientPolynomialFoldCalls.setup_execution 4 5 advanceAssignments (by decide) rfl copied rfl
  have hFinalData : final.indices 67104=q ∧ final.indices 67100=L ∧ final.indices 67191=1 := by
    simp [final,prepared_indices,advanceAssignments,run,applyAssignment,value,destination,
      hcCopy.counter_eq,hcCopy.length_eq,hcCopy.one_eq]
  refine ⟨5+(ticks+1)+3,final,?_,by omega,rfl,hFinalData.1,hFinalData.2.1,hFinalData.2.2,?_⟩
  · rw [execute_add,execute_add,eReady,Option.bind_some,eCopy,Option.bind_some,eFinal]
  · refine ⟨?_,by omega,?_,?_,?_,?_⟩
    · have hc:=advance_cached L D source output q copied hcCopy
      apply cached_transfer _ _ _ _ _ _ _ hc
      intro i _
      change Function.update final.indices 67104 (final.indices 67104+final.indices 67191) i=
        Function.update (run advanceAssignments copied).indices 67104
          ((run advanceAssignments copied).indices 67104+(run advanceAssignments copied).indices 67191) i
      rw [show final.indices=(run advanceAssignments copied).indices from
        prepared_indices 4 5 advanceAssignments copied]
    · intro r hri i hii
      change readComplex final.memory output (r*D+i)=_
      rw [show final.memory=copied.memory from prepared_memory 4 5 advanceAssignments copied]
      exact hValues r hri i hii
    · intro x hx
      change final.memory x=initial.memory x
      exact (congrFun (prepared_memory 4 5 advanceAssignments copied) x).trans (hMemory x hx)
    · intro i hii
      have hne : i ≠ 67104 := by omega
      simp only [countedLoopBump,Function.update_of_ne hne]
      rw [show final.indices=(run advanceAssignments copied).indices from
        prepared_indices 4 5 advanceAssignments copied,
        assignments_high advanceAssignments (Or.inr (Or.inr (Or.inl rfl))) copied i hii]
      exact (hi i (by omega)).trans (hReady.indexFrame i hii)
    · intro i hii
      change final.registers i=initial.registers i
      exact (congrFun (prepared_reals 4 5 advanceAssignments copied) i).trans
        ((hr i (by omega)).trans (hReady.realFrame i hii))

end NLAQuotientPolynomialFoldBody
