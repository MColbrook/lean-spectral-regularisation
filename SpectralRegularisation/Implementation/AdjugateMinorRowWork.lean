module

public import SpectralRegularisation.Implementation.AdjugateMinorStageWork
public import SpectralRegularisation.Implementation.AdjugateMinorCopyCallWork
public import SpectralRegularisation.Implementation.AdjugateMinorWordFrameWork
public import SpectralRegularisation.Implementation.AdjugateMinorDomainWork

@[expose] public section

noncomputable section
namespace NLAAdjugateMinorRow
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAAdjugateMinorProgram NLAAdjugateMinorCache NLAAdjugateMinorControl
open NLAAdjugateMinorStage NLAAdjugateMinorCopyCall NLAAdjugateMinorWordFrame
open NLAAdjugateMinorDomain NLAAdjugateMinorAlgebra

theorem row_execute (k source output deletedRow deletedCol row : ℕ) (s : MachineState)
 (hp : s.pc=address 2) (h : Cached k source output deletedRow deletedCol row s)
 (hk : 0<k) (hdR : deletedRow<k) (hdC : deletedCol<k) (hr : row<k-1)
 (hSep : source+2*k*k ≤ output) :
 ∃ ticks final,execute batchProgram ticks s=some final ∧ final.pc=address 9 ∧
 ticks ≤ 12*(k-1)+40 ∧ Cached k source output deletedRow deletedCol row final ∧
 (∀ j<k-1,readComplex final.memory (output+2*(row*(k-1))) j=
  readComplex s.memory (source+2*(skipIndex deletedRow row*k)) (skipIndex deletedCol j)) ∧
 (∀ x,x<output+2*(row*(k-1)) ∨ output+2*(row*(k-1))+2*(k-1) ≤ x → final.memory x=s.memory x) ∧
 (∀ i,52100 ≤ i → final.indices i=s.indices i) ∧
 (∀ i,32 ≤ i → final.registers i=s.registers i) := by
 let m:=mappedState s deletedRow row
 let p:=assignmentResult 5 6 prefixAssignments m
 have hm:=map_execute k source output deletedRow deletedCol row s hp h
 have hcm:=mapped_cached k source output deletedRow deletedCol row s h
 have hcp:=prefix_result_cached k source output deletedRow deletedCol row m hcm
 have hmp : m.indices 52007=skipIndex deletedRow row := by simp [m,mappedState]
 have hready : p.indices 0=2*deletedCol ∧
  p.indices 15=source+2*(skipIndex deletedRow row*k) ∧
  p.indices 16=output+2*(row*(k-1)) ∧
  p.indices 52008=source+2*(skipIndex deletedRow row*k) ∧
  p.indices 52009=output+2*(row*(k-1)) := by
  simpa [p,assignmentResult,callResult,relocateState] using
   prefix_ready k source output deletedRow deletedCol row {m with pc:=0}
    (cached_pc k source output deletedRow deletedCol row 0 m hcm) hmp
 have hep : execute batchProgram 10 m=some p := by
  simpa [p,prefixAssignments] using assignments_execute 5 6 prefixAssignments (by decide) rfl m rfl
 have hSource:=source_row_before_output k source output deletedRow row hk hdR hr hSep
 obtain ⟨t1,c1,he1,hpc1,ht1,hcopy1,hframe1,hi1,hreal1⟩:=
  copy_call 6 7 (2*deletedCol) (source+2*(skipIndex deletedRow row*k))
   (output+2*(row*(k-1))) (by decide) rfl p rfl
   hready.1 hready.2.1 hready.2.2.1 (by omega)
 have hcc1:=cached_transfer k source output deletedRow deletedCol row p c1 hcp
  (fun i hi=>hi1 i (by omega))
 have hs1 : c1.indices 52008=source+2*(skipIndex deletedRow row*k) :=
  (hi1 _ (by decide)).trans hready.2.2.2.1
 have ho1 : c1.indices 52009=output+2*(row*(k-1)) :=
  (hi1 _ (by decide)).trans hready.2.2.2.2
 let q:=assignmentResult 7 8 suffixAssignments c1
 have hcq:=suffix_result_cached k source output deletedRow deletedCol row c1 hcc1
 have hqready : q.indices 0=2*(k-1-deletedCol) ∧
  q.indices 15=source+2*(skipIndex deletedRow row*k)+2*(deletedCol+1) ∧
  q.indices 16=output+2*(row*(k-1))+2*deletedCol := by
  simpa [q,assignmentResult,callResult,relocateState] using
   suffix_ready k source output deletedRow deletedCol row {c1 with pc:=0}
    (cached_pc k source output deletedRow deletedCol row 0 c1 hcc1) hs1 ho1
 have heq : execute batchProgram 7 c1=some q := by
  simpa [q,suffixAssignments] using assignments_execute 7 8 suffixAssignments (by decide) rfl c1 hpc1
 have hSuffix:=suffix_source_before_output k (source+2*(skipIndex deletedRow row*k))
  (output+2*(row*(k-1))) deletedCol hdC hSource
 obtain ⟨t2,c2,he2,hpc2,ht2,hcopy2,hframe2,hi2,hreal2⟩:=
  copy_call 8 9 (2*(k-1-deletedCol))
   (source+2*(skipIndex deletedRow row*k)+2*(deletedCol+1))
   (output+2*(row*(k-1))+2*deletedCol) (by decide) rfl q rfl
   hqready.1 hqready.2.1 hqready.2.2 (by omega)
 have hcc2:=cached_transfer k source output deletedRow deletedCol row q c2 hcq
  (fun i hi=>hi2 i (by omega))
 have hmMemory : m.memory=s.memory := rfl
 have hpMemory : p.memory=s.memory := (assignment_memory 5 6 prefixAssignments m).trans hmMemory
 have hqMemory : q.memory=c1.memory := assignment_memory 7 8 suffixAssignments c1
 have heWhole : execute batchProgram (2+(10+(t1+(7+t2)))) s=some c2 := by
  rw [execute_add,hm,Option.bind_some,execute_add,hep,Option.bind_some,
   execute_add,he1,Option.bind_some,execute_add,heq,Option.bind_some]
  exact he2
 refine ⟨2+(10+(t1+(7+t2))),c2,heWhole,hpc2,?_,hcc2,?_,?_,?_,?_⟩
 · have hc:=split_count k deletedCol hdC
   omega
 · intro j hj
   exact deleted_column_words s.memory c1.memory c2.memory (k-1) deletedCol
    (source+2*(skipIndex deletedRow row*k)) (output+2*(row*(k-1))) (by omega) (by omega)
    (by simpa only [hpMemory] using hcopy1) (by simpa only [hpMemory] using hframe1)
    (by simpa only [hqMemory] using hcopy2) (by simpa only [hqMemory] using hframe2) j hj
 · exact deleted_column_frame s.memory c1.memory c2.memory (k-1) deletedCol
    (output+2*(row*(k-1))) (by omega)
    (by simpa only [hpMemory] using hframe1) (by simpa only [hqMemory] using hframe2)
 · intro i hi
   calc
    c2.indices i=q.indices i := hi2 i (by omega)
    _=c1.indices i := assignment_high 7 8 suffixAssignments (Or.inr (Or.inr (Or.inl rfl))) c1 i hi
    _=p.indices i := hi1 i (by omega)
    _=m.indices i := assignment_high 5 6 prefixAssignments (Or.inr (Or.inl rfl)) m i hi
    _=s.indices i := by simp [m,mappedState,show i≠52007 by omega]
 · intro i hi
   calc
    c2.registers i=q.registers i := hreal2 i hi
    _=c1.registers i := congrFun (assignment_reals 7 8 suffixAssignments c1) i
    _=p.registers i := hreal1 i hi
    _=m.registers i := congrFun (assignment_reals 5 6 prefixAssignments m) i
    _=s.registers i := rfl

end NLAAdjugateMinorRow
end
