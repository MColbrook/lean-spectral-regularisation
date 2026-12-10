module

public import SpectralRegularisation.Implementation.RootBatchExactHeadSourceGeneratorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000
namespace NLARootBatch.ExactHead
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLAResolventTrueVectors NLARootGeneralCandidate NLARootBatch.Gather
  NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootIndividualReference NLARootBatch.ReferencePrecision
  NLARootLocalStagePotential NLAIndividualReferenceSelector NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventStoredSourceData
def sourceTables (left:Bool):=sequenceProgram (sourceGenerator left) (gatherHeadTriangle left)
structure ThreeSourceTables {n r l d:ℕ} (D:SourceData n r l) (levels:Fin n→ℕ) (left:Bool) (R:CMatrix n) (size:d≤n) (f:MachineState):Prop where
  A:StoredMat (sortedSource D levels left).transpose 187414 f
  poles:StoredVec (sortedPoles D levels left) 181231 f
  Rtop:StoredMat (headRows R d size).transpose 187416 f
def immutableHeadPorts:List ℕ:=[187200,185150,181210,181211,113707,113711,113712]
theorem produce_three_source_tables {p:Parameters} {r l j F G d:ℕ} {seed current:CMatrix p.n} {ref ready chose:MachineState}
    (obs:RoundObservation p seed current j ref ready chose) (flag:chose.indices 114016=2) (D:SourceData p.n r l)
    (W:D.W₀=physicalW p.n ref) (left:Bool) (R:CMatrix p.n) (size:d≤p.n) (a:MachineState) (pc:a.pc=0)
    (dim:a.indices 180000=p.n) (n0:a.indices 187200=p.n) (d0:a.indices 185150=d)
    (width:a.indices (wPort left)=numeratorWidth left r l) (TR:StoredMat R.transpose (trianglePort left) a):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let w:=numeratorWidth left r l
    SourceView p.n levels D.X₀ D.W₀ D.eigenvals F a → NumeratorInputs D G a → G≤a.indices 31 →
    ∃ t f,execute (sourceTables left) t a=some f ∧ Halted (sourceTables left) f ∧
      t≤23*p.n*w+106*p.n+4519*p.n*p.L+21*(p.n*w+w+1)+p.n*(12*d+13)+63 ∧ ThreeSourceTables D levels left R size f ∧ a.indices 31≤f.indices 31 ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧ (∀ k,k∈immutableHeadPorts → f.indices k=a.indices k):=by
  intro levels w view inputs fresh
  obtain ⟨v,b,source,hb,price,A,P,up,mem,idx⟩:=execute_source_generator obs flag D W left a pc dim n0 width view inputs fresh
  change v≤23*p.n*w+106*p.n+4519*p.n*p.L+21*(p.n*w+w+1)+41 at price
  let c:={b with pc:=0}
  have T:=TR.move (b:=c) (idx _ (by cases left <;> decide) (by cases left <;> decide)) up mem
  have n:c.indices 180000=p.n:=(idx _ (by decide) (by decide)).trans dim
  have d':c.indices 185150=d:=(idx _ (by decide) (by decide)).trans d0
  obtain ⟨u,f,run,hf,time,ptr,top,read,old,ix,_⟩:=gather_head_triangle left p.n d size R c rfl n d' T.span (fun i j=>congrFun (congrFun T.data j) i)
  have grows:c.indices 31≤f.indices 31:=by rw [top];omega
  have A0:StoredMat (sortedSource D levels left).transpose 187414 c:=⟨A.data,A.span⟩
  have P0:StoredVec (sortedPoles D levels left) 181231 c:=⟨P.data,P.span⟩
  have Aa:=A0.move (ix _ (by decide) (by decide)) grows old
  have Pp:=P0.move (ix _ (by decide) (by decide)) grows old
  have Rr:StoredMat (headRows R d size).transpose 187416 f:=⟨read,by rw [ptr,top]⟩
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ source hb run,halted_sequence _ _ _ hf,by omega,
    ⟨⟨Aa.data,Aa.span⟩,⟨Pp.data,Pp.span⟩,⟨Rr.data,Rr.span⟩⟩,up.trans grows,fun x hx=>(old x (hx.trans_le up)).trans (mem x hx),?_⟩
  intro k hk
  have small:k∈headSourceControl:=by simp only [immutableHeadPorts,headSourceControl,List.mem_cons,List.not_mem_nil,or_false] at hk ⊢;omega
  simp only [immutableHeadPorts,List.mem_cons,List.not_mem_nil,or_false] at hk
  exact (ix k (by omega) (by omega)).trans (idx k small (by omega))
end NLARootBatch.ExactHead
end
