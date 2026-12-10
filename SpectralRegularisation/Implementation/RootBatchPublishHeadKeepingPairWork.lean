module

public import SpectralRegularisation.Implementation.RootBatchPublishPhysicalHeadWork
public import SpectralRegularisation.Implementation.RootBatchAuxiliaryHeadOutputWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000
namespace NLARootBatch.ExactHead
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate NLARootBatch.Gather NLARootBatch.ReferenceTransport
  NLARootBatch.ReferencePrecision NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector NLABalancedRecoveryStageSequence
  NLANaturalIndexCode NLAFFTClientCauchyDenseCanonicalData
open NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseTailData
open scoped Matrix.Norms.L2Operator
theorem publish_head_retaining_pair {q k:ℕ} (sch:NLAFixedRankMatrix.Scheme q k) (hq:2≤q)
    {p:Parameters} {r l j F G d:ℕ} {seed current:CMatrix p.n} {ref ready chose:MachineState}
    (obs:RoundObservation p seed current j ref ready chose) (flag:chose.indices 114016=2)
    (D:SourceData p.n r l) (z:Fin p.n→ℂ) (pick:Selected D z) (values:D.eigenvals=physicalValues p.n ref)
    (W:D.W₀=physicalW p.n ref) (near:∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n)) (rad:‖D.B‖≤3/2)
    (inj:Function.Injective z) (side:Bool) (R:Bool→CMatrix p.n) (size:d≤p.n) (a:MachineState) (pc:a.pc=0):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let w:=numeratorWidth side r l
    HeadMemory D z pick lv R d F G a →
    ∃ (t heap:ℕ) (f:MachineState),execute (publishedHead sch side) t a=some f ∧ Halted (publishedHead sch side) f ∧
      t≤wholeClock 32 q k p.n w d heap+operandBill p.n w d p.L+3 ∧
      a.indices 31≤f.indices (headSlot side) ∧ f.indices 31=f.indices (headSlot side)+p.n ∧
      (∀ i,f.memory (f.indices (headSlot side)+i.val)=selectedHeadValue D z pick lv R size side i) ∧
      HeadMemory D z pick lv R d F G f ∧ (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      ∀ k,k∈sharedHeadPorts++auxiliaryHeadPorts → k≠headSlot side → f.indices k=a.indices k:=by
  intro lv w M
  obtain ⟨pi,ti,apart⟩:=observed_head_geometry obs D z side values near rad inj
  obtain ⟨u,heap,b,go,hb,bill,base,front,words,old,ix⟩:=persistent_reference_head_squares sch hq obs flag D z pick W side (R side) size a pc
    M.dim M.order M.cut M.raw M.nodes (M.bank side) M.source M.numer M.bound pi ti apart
  obtain ⟨_,_,b',go',hb',_,_,_,_,_,extra⟩:=auxiliary_reference_head_squares sch hq obs flag D z pick W side (R side) size a pc
    M.dim M.order M.cut M.raw M.nodes (M.bank side) M.source M.numer M.bound pi ti apart
  obtain ⟨_,es⟩:=execute_halted_trace_unique _ _ _ _ _ _ go' go hb' hb
  subst b'
  let c:={b with pc:=0}
  let f:=run (markPort (headSlot side) 187403) c
  obtain ⟨write,hf,_⟩:=program_correct (markPort (headSlot side) 187403) c rfl
  have fm:f.memory=b.memory:=run_memory _ _
  have ptr:f.indices (headSlot side)=b.indices 187403:=by cases side <;> simp [f,c,headSlot,markPort,run,applyAssignment,NLANaturalIndexCode.value,destination]
  have fi (k:ℕ) (hi:3<k) (ne:k≠headSlot side):f.indices k=b.indices k:=by
    simp [f,c,markPort,run,applyAssignment,NLANaturalIndexCode.value,destination,Function.update_of_ne ne,Function.update_of_ne (show k≠3 by omega)]
  have ft:f.indices 31=b.indices 31:=fi _ (by decide) (by cases side <;> decide)
  have up:a.indices 31≤f.indices 31:=by omega
  have phase (k:ℕ) (hk:k∈sharedHeadPorts++auxiliaryHeadPorts) (ne:k≠headSlot side):f.indices k=a.indices k:=
    by
    rw [List.mem_append] at hk
    rcases hk with orig|aux
    · exact (fi k (by simp only [sharedHeadPorts,List.mem_cons,List.not_mem_nil,or_false] at orig;omega) ne).trans (ix k orig)
    · exact (fi k (by simp only [auxiliaryHeadPorts,List.mem_cons,List.not_mem_nil,or_false] at aux;omega) ne).trans (extra k aux)
  have source:=M.move_data (b:=f) up (fun x hx=>(congrFun fm x).trans (old x hx)) (fun k hk=>phase k
    (List.mem_append.mpr (Or.inl (by simp only [headDataPorts,sharedHeadPorts,List.mem_cons,List.not_mem_nil,or_false] at hk ⊢;omega)))
    (by cases side <;> simp only [headDataPorts,headSlot,Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at hk ⊢ <;> omega))
  refine ⟨_,heap,_,execute_sequence _ _ _ _ _ _ _ go hb write,halted_sequence _ _ _ hf,?_,ptr.symm ▸ base,?_,?_,?_,?_,phase⟩
  · change u≤wholeClock 32 q k p.n w d heap+operandBill p.n w d p.L at bill
    change u+1+2≤_;omega
  · change f.indices 31=f.indices (headSlot side)+p.n;rw [ft,ptr,front]
  · intro i;change f.memory (f.indices (headSlot side)+i.val)=_;rw [fm,ptr];exact words i
  · exact source.move_data (Nat.le_refl _) (fun _ _=>rfl) (fun _ _=>rfl)
  · intro x hx;exact (congrFun fm x).trans (old x hx)
end NLARootBatch.ExactHead
end
