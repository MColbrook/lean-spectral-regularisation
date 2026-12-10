module

public import SpectralRegularisation.Implementation.QuotientPolynomialPackingEffectsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientPolynomialPackingBody
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAQuotientPolynomialPackingProgram NLAQuotientPolynomialPackingCalls
open NLAQuotientPolynomialPackingCached NLAQuotientPolynomialPackingInvariant
open NLAQuotientPolynomialPackingEffects

theorem body_execution (m b source output q : ℕ) (initial s : MachineState)
    (hp : s.pc=address 3) (hq : q<m) (hsep : source+2*m*b ≤ output)
    (h : RunInvariant m b source output initial q s) :
    ∃ticks final,execute packingProgram ticks s=some final ∧ ticks ≤ 11*b+17 ∧
      final.pc=address 6 ∧ final.indices 66104=q ∧ final.indices 66100=m ∧ final.indices 66191=1 ∧
      RunInvariant m b source output initial (q+1)
        (countedLoopBump final 66104 66191 (address 2)) := by
  let ready:=prepared 3 4 rowAssignments s
  have hRow:=row_prepared m b source output q s h.cached
  have hcReady : Cached m b source output q ready :=
    cached_transfer _ _ _ _ _ (run rowAssignments s) ready hRow.1
      (fun i _=>congrFun (prepared_indices 3 4 rowAssignments s) i)
  have hReady : RunInvariant m b source output initial q ready := by
    apply invariant_transfer _ _ _ _ _ initial s ready h hcReady
    · exact prepared_memory 3 4 rowAssignments s
    · intro i hi
      rw [prepared_indices]
      exact assignments_high rowAssignments (Or.inr (Or.inl rfl)) s i hi
    · intro i _
      exact congrFun (prepared_reals 3 4 rowAssignments s) i
  have hReadyData : ready.indices 0=b ∧ ready.indices 16=source+q*(2*b) ∧
      ready.indices 17=output+q*(4*b) ∧ ready.indices 20=1 := by
    simpa only [ready,prepared_indices] using hRow.2
  obtain ⟨ticks,z,he,hh,_hpc,hv,hf,_hcount,hi,hr,ht⟩:=
    NLAToomStridedGather.gatherProgram_correct b (source+q*(2*b)) (output+q*(4*b)) 1
      {ready with pc:=0} rfl hReadyData.1 hReadyData.2.1 hReadyData.2.2.1 hReadyData.2.2.2
        (by omega) (Or.inr (row_separated m b source output q hq hsep))
  let copied:=callResult 4 5 z
  have eReady : execute packingProgram 5 s=some ready :=
    NLAQuotientPolynomialPackingCalls.setup_execution 3 4 rowAssignments (by decide) rfl s hp
  have eCopy : execute packingProgram (ticks+1) ready=some copied :=
    execute_call 4 5 NLAToomStridedGather.gatherProgram (by decide) rfl ready z rfl ticks he hh
  have hcCopy : Cached m b source output q copied :=
    cached_transfer _ _ _ _ _ ready copied hcReady (fun i hii=>hi i (by omega))
  have hValues : ∀r,r<2*m → ∀i,i<2*b →
      readComplex copied.memory output (r*(2*b)+i)=packedValue m b source initial.memory (q+1) r i := by
    apply copied_row_values m b source output q initial ready copied hReady hq hsep
    · intro i hii
      change readComplex z.memory (output+q*(4*b)) i=readComplex ready.memory (source+q*(2*b)) i
      simpa only [NLAToomStridedGather.complexWord,readComplex,Nat.one_mul] using hv i hii
    · exact hf
  have hMemory : ∀x,x<output ∨ output+8*m*b ≤ x → copied.memory x=initial.memory x :=
    copied_row_frame m b output q initial ready copied hq hReady.memoryFrame hf
  let final:=prepared 5 6 advanceAssignments copied
  have eFinal : execute packingProgram 3 copied=some final :=
    NLAQuotientPolynomialPackingCalls.setup_execution 5 6 advanceAssignments (by decide) rfl copied rfl
  have hFinalData : final.indices 66104=q ∧ final.indices 66100=m ∧ final.indices 66191=1 := by
    simp [final,prepared_indices,advanceAssignments,run,applyAssignment,value,destination,
      hcCopy.counter_eq,hcCopy.rows_eq,hcCopy.one_eq]
  refine ⟨5+(ticks+1)+3,final,?_,by omega,rfl,hFinalData.1,hFinalData.2.1,hFinalData.2.2,?_⟩
  · rw [execute_add,execute_add,eReady,Option.bind_some,eCopy,Option.bind_some,eFinal]
  · refine ⟨?_,by omega,?_,?_,?_,?_⟩
    · have hc:=advance_cached m b source output q copied hcCopy
      apply cached_transfer _ _ _ _ _ _ _ hc
      intro i _
      change Function.update final.indices 66104 (final.indices 66104+final.indices 66191) i=
        Function.update (run advanceAssignments copied).indices 66104
          ((run advanceAssignments copied).indices 66104+(run advanceAssignments copied).indices 66191) i
      rw [show final.indices=(run advanceAssignments copied).indices from
        prepared_indices 5 6 advanceAssignments copied]
    · intro r hri i hii
      change readComplex final.memory output (r*(2*b)+i)=_
      rw [show final.memory=copied.memory from prepared_memory 5 6 advanceAssignments copied]
      exact hValues r hri i hii
    · intro x hx
      change final.memory x=initial.memory x
      exact (congrFun (prepared_memory 5 6 advanceAssignments copied) x).trans (hMemory x hx)
    · intro i hii
      change (countedLoopBump final 66104 66191 (address 2)).indices i=initial.indices i
      have hne : i ≠ 66104 := by omega
      simp only [countedLoopBump,Function.update_of_ne hne]
      rw [show final.indices=(run advanceAssignments copied).indices from
        prepared_indices 5 6 advanceAssignments copied,
        assignments_high advanceAssignments (Or.inr (Or.inr (Or.inl rfl))) copied i hii]
      exact (hi i (by omega)).trans (hReady.indexFrame i hii)
    · intro i hii
      change final.registers i=initial.registers i
      exact (congrFun (prepared_reals 5 6 advanceAssignments copied) i).trans
        ((hr i (by omega)).trans (hReady.realFrame i hii))

end NLAQuotientPolynomialPackingBody
