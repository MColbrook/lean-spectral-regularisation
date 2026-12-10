module

public import SpectralRegularisation.Implementation.RootBatchReferenceProcessGeometricTicketWork
public import SpectralRegularisation.Implementation.RootBatchReferenceTicketConsumerControlWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2600000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open NLABalancedRecoveryStageSequence DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed NLANaturalIndexCode
def visitAtlasTicket(side:Bool):=sequenceProgram (processMomentPairTicket side) (program tickTicketRow)
def visitTicketKept(k:ℕ):Prop:=ticketPassIndex k ∧ k∉[192460,192461,192463,192464]
instance(k:ℕ):Decidable (visitTicketKept k):=inferInstanceAs (Decidable (_ ∧ _))
theorem visit_stored_geometric_ticket {n d p floor top start T r s B E h g:ℕ} {side:Bool} {x:Fin (n-d)→ℂ}
    {U:Fin (n-d)→Fin r→ℂ} {R:ℕ→ℕ→ℂ} {seed features old a:MachineState}
    (bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed) (hist:FeaturePrefix bk (T+1) 0 features)
    (last:E=B+featureSlabSize T (n-d) (r*s)) (final:old.indices 31=productSlabEnd E (n-d) (r*s) (T+1))
    (same:∀ z,z<E → old.memory z=features.memory z) (h0:h<T+1)(g0:g<T+1)
    (i:Fin (n-d)) (ic:FirstCellRank x h i) 
    (depth:h≤g) (rep:Fin (n-d))
    (active:rep∈(bk.record h h0 i ic).rows)
    (ctl:ActivePairControls a side (n-d) (r*s) (seed.indices (gramDirectoryPort side)) h i.val g B E
      (bk.record h h0 i ic).cols.length (bk.record h h0 i ic).rows.length (bk.record h h0 i ic).invPtr)
    (ticket:PairTicket x g rep (a.indices 192460) a.memory)
    (cached:ComputedColumns p floor (descriptorAddress (seed.indices (gramDirectoryPort side)) (n-d) h i.val) E (r*s) h (r*s) i
      (bk.record h h0 i ic) (fun b z=>NLAPolynomialDegree.readComplex features.memory (featureSlabSlot B (n-d) (r*s) h i.val) (z*(r*s)+b)) old)
    (n1:1≤n)(unit:∀ c,(∑ z,Complex.normSq (U z c))≤1) (pc:a.pc=0)(positive:0<a.indices 192101)
    (rows:(g+1)*(n-d)*(r*s)≤a.indices 192101)(cols:(h*(n-d)+i.val)*(r*s)+r*s≤a.indices 192101)
    (room:a.indices 192100+2*(a.indices 192101)^2≤a.indices 31)
    (previous:old.indices 31≤a.indices 192100) (current:a.indices 192100≤a.indices 31) (frozen:∀ z,z<old.indices 31 → a.memory z=old.memory z):
    let k:=n-d
    let j:Fin k:=(spatialPermutation x g).symm rep
    let J:=sortedRankCell x g j
    let F:=fun a:Fin (r*s)=>cellFeature x U g J (splitTaylor a).1 (splitTaylor a).2.val
    let V:=fun b:Fin (r*s)=>cellFeature x U h (sortedRankCell x h i) (splitTaylor b).1 (splitTaylor b).2.val
    let G:=(tailMatrix d n R)ᴴ*tailMatrix d n R
    let q:=r*s
    let m:=occupiedDegree x g j
    let addr:=measuredPairAddress (a.indices 192100) (a.indices 192101) k q g j.val h i.val
    ∃ t f,execute (visitAtlasTicket side) t a=some f ∧ Halted (visitAtlasTicket side) f ∧
      t≤(if a.memory (a.indices 192460)=0 then 35 else coarseMemberCost top k q m)+5 ∧
      f.indices 192460=a.indices 192460+2 ∧ f.indices 192461=a.indices 192461+1 ∧
      a.indices 31≤f.indices 31 ∧ (∀ z,visitTicketKept z → f.indices z=a.indices z) ∧
      (∀ z,z<a.indices 31 → z<a.indices 192100 → f.memory z=a.memory z) ∧
      (∀ z,z<a.indices 31 → (∀ b,b<q→∀ l,l<q→z≠addr l b ∧ z≠addr l b+1) → f.memory z=a.memory z) ∧
      (a.memory (a.indices 192460)=1 → FirstCellRank x g j ∧ sourceKey (cellWidth g) (x rep)=J ∧
        ∀ alpha beta:Fin q,‖NLAPolynomialDegree.readComplex f.memory (addr alpha.val beta.val) 0-
          (∑ y,∑ t,star (F alpha y)*G y t*V beta t)‖≤128*(k:ℝ)^2*((2:ℝ)^p)⁻¹):=by
  classical
  intro k j J F V G q m addr
  obtain ⟨t,b,trace,hb,result⟩:=process_stored_geometric_ticket bk hist last final same h0 g0 i ic depth rep active ctl ticket
    cached n1 unit pc positive rows cols room previous current frozen
  let b0:MachineState:={b with pc:=0}
  obtain ⟨tick,hh,_⟩:=program_correct tickTicketRow b0 rfl
  obtain ⟨ptr,inc,indices⟩:=tick_ticket_row b0
  rcases result with ⟨off,price,pass⟩|⟨on,first,key,price,pass⟩
  · refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ trace hb tick,halted_sequence _ _ _ hh,?_,
      ptr.trans (congrArg (·+2) (pass.indices _ (by decide) (by decide))),inc.trans (congrArg (·+1) (pass.indices _ (by decide) (by decide))),
      ?_,?_,?_,?_,?_⟩
    · rw [if_pos off];change t+1+4≤35+5;omega
    · exact ((indices 31 (by decide)).trans (pass.indices _ (by decide) (by decide))).ge
    · intro z zf;exact (indices z zf.2).trans (pass.indices z zf.1.1.1.1 zf.1.2.1)
    · intro z _ _;exact (congrFun (run_memory tickTicketRow b0) z).trans (congrFun pass.memory z)
    · intro z _ _;exact (congrFun (run_memory tickTicketRow b0) z).trans (congrFun pass.memory z)
    · intro yes;rw [off] at yes;norm_num at yes
  · obtain ⟨front,high,memory,outside,accurate⟩:=guarded_ticket_frame pass
    refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ trace hb tick,halted_sequence _ _ _ hh,?_,
      ptr.trans (congrArg (·+2) (high _ (by decide +kernel))),inc.trans (congrArg (·+1) (high _ (by decide +kernel))),
      ?_,?_,?_,?_,?_⟩
    · rw [if_neg (by rw [on];norm_num : a.memory (a.indices 192460)≠0)];change t+1+4≤coarseMemberCost top (n-d) (r*s) (occupiedDegree x g ((spatialPermutation x g).symm rep))+5;omega
    · have f31: (run tickTicketRow b0).indices 31=b.indices 31:=indices _ (by decide)
      change a.indices 31≤(run tickTicketRow b0).indices 31
      rw [f31,front];exact Nat.le_add_right _ _
    · intro z zf;exact (indices z zf.2).trans (high z zf.1)
    · intro z fit low;exact (congrFun (run_memory tickTicketRow b0) z).trans (memory z fit low)
    · intro z fit protectedWords;exact (congrFun (run_memory tickTicketRow b0) z).trans (outside z fit protectedWords)
    · intro _;refine ⟨first,key,?_⟩;intro alpha beta
      change ‖NLAPolynomialDegree.readComplex (run tickTicketRow b0).memory _ 0-_‖≤_
      rw [run_memory];exact accurate alpha beta
end NLARootBatch.MomentGeometry
end
