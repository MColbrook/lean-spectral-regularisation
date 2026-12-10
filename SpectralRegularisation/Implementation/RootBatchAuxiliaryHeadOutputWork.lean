module

public import SpectralRegularisation.Implementation.RootBatchExactHeadFromReferenceTablesWork
public import SpectralRegularisation.Implementation.RootBatchProtectedHeadPortsWork
public import SpectralRegularisation.Implementation.RootBatchExactHeadActualQueriesWork
public import SpectralRegularisation.Implementation.RootBatchExactHeadFullClockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 16000
namespace NLARootBatch.ExactHead
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAResolventTrueVectors NLARootGeneralCandidate NLARootBatch.Gather
  NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootIndividualReference NLARootBatch.ReferencePrecision
  NLARootLocalStagePotential NLAIndividualReferenceSelector NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseTailData
theorem auxiliary_reference_head_squares {q k:ℕ} (sch:NLAFixedRankMatrix.Scheme q k) (hq:2≤q)
    {p:Parameters} {r l j F G d:ℕ} {seed current:CMatrix p.n} {ref ready chose:MachineState}
    (obs:RoundObservation p seed current j ref ready chose) (flag:chose.indices 114016=2) (D:SourceData p.n r l) (z:Fin p.n→ℂ) (pick:Selected D z)
    (W:D.W₀=physicalW p.n ref) (left:Bool) (R:CMatrix p.n) (size:d≤p.n) (a:MachineState) (pc:a.pc=0)
    (dim:a.indices 180000=p.n) (n0:a.indices 187200=p.n) (d0:a.indices 185150=d) (raw:AbsoluteAdjugateSources D z pick a)
    (nodes:StoredVec z 113707 a) (bank:StoredMat R.transpose (trianglePort left) a):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let w:=numeratorWidth left r l
    let targets:=orientedNodes left z
    let poles:=sortedPoles D levels left
    let Y:=coordinates poles targets (sortedSource D levels left) (selectedCoordinates D z pick left)
    SourceView p.n levels D.X₀ D.W₀ D.eigenvals F a → NumeratorInputs D G a → G≤a.indices 31 →
    Function.Injective poles → Function.Injective targets → (∀ i j,targets i≠poles j) →
    ∃ (t heap:ℕ) (f:MachineState),execute (fullHeadProgram sch left) t a=some f ∧ Halted (fullHeadProgram sch left) f ∧
      t≤wholeClock 32 q k p.n w d heap+operandBill p.n w d p.L ∧ a.indices 31≤f.indices 187403 ∧ f.indices 31=f.indices 187403+p.n ∧
      (∀ i:Fin p.n,f.memory (f.indices 187403+i.val)=headSquares p.n d R Y size i) ∧ (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧ ∀ k,k∈auxiliaryHeadPorts → f.indices k=a.indices k:=by
  intro levels w targets poles Y view inp fresh pi ti apart
  have wid:a.indices (wPort left)=w:=by cases left <;> first | exact raw.rightWidth | exact raw.leftWidth
  obtain ⟨v,b,execB,hb,first,T,up,old,idx⟩:=produce_three_source_tables obs flag D W left R size a pc dim n0 d0 wid bank view inp fresh
  let c:={b with pc:=0}
  have rawC:=adjugates_move (b:=c) raw (fun i hi=>idx i (by simp only [List.mem_cons,List.not_mem_nil,or_false,immutableHeadPorts] at hi ⊢;omega)) up old
  have targetC:=nodes.move (b:=c) (idx _ (by decide)) up old
  have dimC:c.indices 187200=p.n:=(idx _ (by decide)).trans n0
  obtain ⟨u,g,execG,hg,second,U,V,inc,mem,ix⟩:=actual_query_generators D z pick left c rfl dimC rawC targetC
  let h:={g with pc:=0}
  have A0:StoredMat (sortedSource D levels left).transpose 187414 c:=⟨T.A.data,T.A.span⟩
  have P0:StoredVec poles 181231 c:=⟨T.poles.data,T.poles.span⟩
  have R0:StoredMat (headRows R d size).transpose 187416 c:=⟨T.Rtop.data,T.Rtop.span⟩
  have A:=A0.move (b:=h) (ix _ (by decide)) inc mem
  have P:=P0.move (b:=h) (ix _ (by decide)) inc mem
  have Tr:=R0.move (b:=h) (ix _ (by decide)) inc mem
  have hw:h.indices (wPort left)=w:=(ix _ (by cases left <;> decide)).trans ((idx _ (by cases left <;> decide)).trans wid)
  have Op:HeadOperands left poles targets (sortedSource D levels left) (selectedCoordinates D z pick left) R size h:=
    ⟨(ix _ (by decide)).trans dimC,hw,(ix _ (by decide)).trans ((idx _ (by decide)).trans d0),
      V.data,P.data,U.data,A.data,Tr.data,V.span,P.span,U.span,A.span,Tr.span⟩
  obtain ⟨s,f,execF,hf,third,base,ft,energy,original,ih⟩:=exact_head_from_operands sch hq left poles targets _ _ R size pi ti apart h rfl Op
  change v≤23*p.n*w+106*p.n+4519*p.n*p.L+21*(p.n*w+w+1)+p.n*(12*d+13)+63 at first
  change u≤42*(p.n*w+p.n+1) at second
  change s≤wholeClock 32 q k p.n w d (h.indices 31+2*(p.n*d))+p.n*(10*d+19)+27 at third
  refine ⟨_,h.indices 31+2*(p.n*d),_,execute_sequence _ _ _ _ _ _ _ execB hb (execute_sequence _ _ _ _ _ _ _ execG hg execF),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,?_,?_,energy,?_,?_⟩
  · unfold operandBill;omega
  · change a.indices 31≤f.indices 187403;rw [base];exact (up.trans inc).trans (Nat.le_add_right (h.indices 31) _)
  · change f.indices 31=f.indices 187403+p.n;rw [base];exact ft
  · intro x hx;exact (original x (hx.trans_le (up.trans inc))).trans ((mem x (hx.trans_le up)).trans (old x hx))
  · intro k member
    obtain ⟨t1,t2⟩:=auxiliary_head_preparations left k member
    have v1:=execute_keeps_index _ _ _ _ _ t1 execB
    have v2:=execute_keeps_index _ _ _ _ _ t2 execG
    simp only [auxiliaryHeadPorts,List.mem_cons,List.not_mem_nil,or_false] at member
    exact (ih k (by omega) (by omega)).trans (v2.trans v1)
end NLARootBatch.ExactHead
end
