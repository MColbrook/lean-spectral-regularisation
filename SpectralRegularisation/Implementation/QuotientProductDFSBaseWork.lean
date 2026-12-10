module

public import SpectralRegularisation.Implementation.QuotientProductDFSDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSBase
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
open NLAQuotientProductDFSProgram NLAQuotientProductDFSCalls
open NLAQuotientProductDFSCached NLAQuotientProductDFSData

theorem base_node (hRoot arenaRoot aRoot bRoot h arena S a b : ℕ)
    (s : MachineState) (hp : s.pc=address 3) (hg : Globals hRoot arenaRoot aRoot bRoot s)
    (hn : NodeData h arena S s) (hSmall : h ≤ 5)
    (ha : s.indices 73104=a) (hb : s.indices 73105=b)
    (hA : a+2*2^h ≤ arena) (hB : b+2*2^h ≤ arena) :
    ∃ticks final,execute dfsProgram ticks s=some final ∧ final.pc=address 25 ∧
      NodeResult h arena a b S s final ∧
      ticks ≤ (NLAQuotientProductBaseRoot.baseConstant+7)*2^h := by
 let ready:=prepared 3 4 baseAssignments s
 have heReady:=setup_execution 3 4 baseAssignments (by decide) rfl s hp
 have hd : ready.indices 71000=2^h ∧ ready.indices 71001=a ∧ ready.indices 71002=b ∧
     ready.indices 71003=arena ∧ ready.indices 71004=arena+4*2^h := by
  simpa only [ready,prepared_indices] using base_ready hRoot arenaRoot aRoot bRoot h arena S a b s hg hn ha hb
 have hN : 0<2^h := pow_pos (by decide) h
 have h32 : 2^h ≤ 32 := by
  have hle : 2^h ≤ 2^5 := Nat.pow_le_pow_right (by decide) hSmall
  simpa using hle
 obtain ⟨ticks,z,he,hh,_hzpc,hr,ht⟩:=
  NLAQuotientProductBaseRoot.baseProgram_correct (2^h) a b arena (arena+4*2^h)
   {ready with pc:=0} rfl hN hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2 hA hB (by omega)
 let final:=callResult 4 25 z
 have heFinal:=execute_call 4 25 NLAQuotientProductBaseProgram.baseProgram
  (by decide) rfl ready z rfl ticks he hh
 have hReadyMemory : ready.memory=s.memory:=prepared_memory 3 4 baseAssignments s
 have hReadyReals : ready.registers=s.registers:=prepared_reals 3 4 baseAssignments s
 have hReadyIndex : ∀i,73000 ≤ i → ready.indices i=s.indices i := by
  intro i hi
  rw [show ready.indices=(run baseAssignments s).indices from prepared_indices 3 4 baseAssignments s]
  exact low_assignments baseAssignments (Or.inl rfl) s i hi
 have hFinalIndex : ∀i,73000 ≤ i → final.indices i=s.indices i := by
  intro i hi
  exact (hr.indexFrame i (by omega)).trans (hReadyIndex i hi)
 refine ⟨baseAssignments.length+1+(ticks+1),final,?_,rfl,?_,?_⟩
 · rw [execute_add,heReady,Option.bind_some]
   exact heFinal
 · refine ⟨node_transfer h arena S s final hn (fun i hk=>hFinalIndex i (by
     have := nodeKey_high i hk;omega)),?_,?_,?_,?_,?_⟩
   · intro i hi
     have hv:=hr.values i hi
     change readComplex (callResult 4 25 z).memory arena i=_
     rw [callResult_memory]
     simpa only [nodeProduct,hReadyMemory] using hv
   · intro x hx
     have hout : NLAQuotientProductBaseData.Outside (2^h) arena (arena+4*2^h) x := by
      simp only [NLAQuotientProductBaseData.Outside]
      omega
     exact (hr.memoryFrame x hout).trans (congrFun hReadyMemory x)
   · intro i hil _hir
     exact hFinalIndex i hil
   · intro i hi
     exact hFinalIndex i (by omega)
   · intro i hi
     exact (hr.realFrame i hi).trans (congrFun hReadyReals i)
 · have hc:=ht.trans (NLAQuotientProductBaseRoot.baseClock_le_linear (2^h) hN h32)
   simp only [baseAssignments,List.length_cons,List.length_nil]
   nlinarith only [hc,hN]

end NLAQuotientProductDFSBase
