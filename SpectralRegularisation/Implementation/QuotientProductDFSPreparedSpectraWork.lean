module

public import SpectralRegularisation.Implementation.QuotientProductDFSSpectrumMeaningWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSPreparedSpectra
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
open NLAQuotientProductDFSProgram NLAQuotientProductDFSCalls NLAQuotientProductDFSCached
open NLAQuotientProductBFSShape NLAQuotientProductDFSSpectrumGeometry
open NLAQuotientProductDFSSpectrumMeaning NLAQuotientProductDFSMemory
open NLAQuotientProductDFSEffects NLAQuotientFFTCoefficientCodec NLAQuotientFFTPrincipalRoot

structure Result (h arena a b S : ℕ) (initial final : MachineState) : Prop where
 node : NodeData h arena S final
 counter_eq : final.indices 73106=0
 left_values : ∀row,row<transformLength h →
  encoded (coefficientDim h) (fun i=>readComplex final.memory (arena+4*2^h) (row*coefficientDim h+i))=
   NLAQuotientFFTOrthogonality.transform (transformLength h)
    ((quotientRoot ℂ (coefficientDim h))^(runtimeStep h)) (NLAQuotientProductDFSMemory.inputClasses h a initial.memory) row
 right_values : ∀row,row<transformLength h →
  encoded (coefficientDim h) (fun i=>readComplex final.memory (arena+12*2^h) (row*coefficientDim h+i))=
   NLAQuotientFFTOrthogonality.transform (transformLength h)
    ((quotientRoot ℂ (coefficientDim h))^(runtimeStep h)) (NLAQuotientProductDFSMemory.inputClasses h b initial.memory) row
 memoryFrame : ∀x,x<arena ∨ arena+512*2^h ≤ x → final.memory x=initial.memory x
 globalFrame : ∀i,73000 ≤ i → i<73100 → final.indices i=initial.indices i
 indexFrame : ∀i,74000 ≤ i → final.indices i=initial.indices i
 realFrame : ∀i,32 ≤ i → final.registers i=initial.registers i

theorem prepare_spectra (hRoot arenaRoot aRoot bRoot h arena S a b : ℕ)
    (s : MachineState) (hp : s.pc=address 5) (hg : Globals hRoot arenaRoot aRoot bRoot s)
    (hn : NodeData h arena S s) (ha : s.indices 73104=a) (hb : s.indices 73105=b)
    (hA : a+2*2^h ≤ arena) (hB : b+2*2^h ≤ arena) :
    ∃ticks final,execute dfsProgram ticks s=some final ∧ final.pc=address 18 ∧
      Result h arena a b S s final ∧ ticks ≤ 6100*2^h*(h+1) := by
 obtain ⟨tl,l,hel,hlpc,hlv,hlm,hli,hlr,hlc⟩:=
  spectrum_correct hRoot arenaRoot aRoot bRoot h arena S a true s hp hg hn ha hA
 have hgl:=globals_transfer hRoot arenaRoot aRoot bRoot s l hg (fun i hi _=>hli i hi)
 have hnl:=node_transfer h arena S s l hn (fun i hi=>hli i (by have :=nodeKey_high i hi;omega))
 have hlb : l.indices 73105=b := (hli _ (by omega)).trans hb
 obtain ⟨tr,r,her,hrpc,hrv,hrm,hri,hrr,hrc⟩:=
  spectrum_correct hRoot arenaRoot aRoot bRoot h arena S b false l hlpc hgl hnl hlb hB
 have hgr:=globals_transfer hRoot arenaRoot aRoot bRoot l r hgl (fun i hi _=>hri i hi)
 have hnr:=node_transfer h arena S l r hnl (fun i hi=>hri i (by have :=nodeKey_high i hi;omega))
 have hlPrefix : ∀x,x<arena → l.memory x=s.memory x := by
  intro x hx
  apply hlm
  constructor <;> left <;> (try simp [target]) <;> omega
 have hrPrefix : ∀x,x<arena+12*2^h → r.memory x=l.memory x := by
  intro x hx
  apply hrm
  constructor <;> left <;> (try simp [target]) <;> omega
 have hInputB : NLAQuotientProductDFSMemory.inputClasses h b l.memory=NLAQuotientProductDFSMemory.inputClasses h b s.memory :=
  inputClasses_of_prefix_frame h b arena l.memory s.memory hB hlPrefix
 let final:=prepared 17 18 counterAssignments r
 have heFinal:=setup_execution 17 18 counterAssignments (by decide) rfl r hrpc
 have hfm : final.memory=r.memory:=prepared_memory 17 18 counterAssignments r
 have hfr : final.registers=r.registers:=prepared_reals 17 18 counterAssignments r
 have hFinalNode : NodeData h arena S final := by
  apply node_transfer h arena S r final hnr
  intro i hi
  apply prepared_index_if
  simp [counterAssignments,destination,nodeKey_ne_counter i hi]
 have hCounter : final.indices 73106=0 := by
  rw [show final.indices=(run counterAssignments r).indices from prepared_indices 17 18 counterAssignments r]
  simp [counterAssignments,run,applyAssignment,value,destination,hgr.zero_eq]
 refine ⟨tl+tr+(counterAssignments.length+1),final,?_,rfl,?_,?_⟩
 · rw [execute_add,execute_add,hel,Option.bind_some,her,Option.bind_some]
   exact heFinal
 · refine ⟨hFinalNode,hCounter,?_,?_,?_,?_,?_,?_⟩
   · intro row hrow
     rw [hfm]
     have hTransfer:=table_class_prefix (transformLength h) (coefficientDim h) (arena+4*2^h) row
      r.memory l.memory hrow (by
       intro x hx
       apply hrPrefix x
       rw [transform_volume h] at hx
       omega)
     exact hTransfer.trans (hlv row hrow)
   · intro row hrow
     rw [hfm]
     simpa [target,hInputB] using hrv row hrow
   · intro x hx
     have hLeftOut : (x<target h arena true ∨ target h arena true+8*2^h ≤ x) ∧
         (x<arena+28*2^h ∨ arena+44*2^h ≤ x) := by
      simp [target] <;> omega
     have hRightOut : (x<target h arena false ∨ target h arena false+8*2^h ≤ x) ∧
         (x<arena+28*2^h ∨ arena+44*2^h ≤ x) := by
      simp [target] <;> omega
     rw [hfm]
     exact (hrm x hRightOut).trans (hlm x hLeftOut)
   · intro i hil hir
     have hfinal:=phase_global_frame counterAssignments (by simp [PhaseAssignments]) r i hil hir
     rw [show final.indices=(run counterAssignments r).indices from prepared_indices 17 18 counterAssignments r]
     exact hfinal.trans ((hri i hil).trans (hli i hil))
   · intro i hi
     have hfinal:=phase_high_frame counterAssignments (by simp [PhaseAssignments]) r i hi
     rw [show final.indices=(run counterAssignments r).indices from prepared_indices 17 18 counterAssignments r]
     exact hfinal.trans ((hri i (by omega)).trans (hli i (by omega)))
   · intro i hi
     exact (congrFun hfr i).trans ((hrr i (by omega)).trans (hlr i (by omega)))
 · have hpos : 0<2^h*(h+1) := Nat.mul_pos (pow_pos (by decide) h) (Nat.succ_pos h)
   simp only [counterAssignments,List.length_cons,List.length_nil]
   nlinarith only [hlc,hrc,hpos]

end NLAQuotientProductDFSPreparedSpectra
