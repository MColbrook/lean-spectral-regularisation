module

public import SpectralRegularisation.Implementation.RootBatchReferenceGuardedActiveTicketWork
public import SpectralRegularisation.Implementation.RootBatchReferenceActiveTicketFirstRankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 2600000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open NLABalancedRecoveryStageSequence DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed
def coarseMemberCost (top k q m:ℕ):ℕ:=109+22*Nat.clog 2 (k+1)+11*Nat.clog 2 (top+1)+(q*q)*(m+1)*(111+22*Nat.clog 2 (k+1))+8*q+3
theorem process_stored_geometric_ticket {n d p floor top start T r s B E h g:ℕ} {side:Bool} {x:Fin (n-d)→ℂ}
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
    ∃ t f,execute (processMomentPairTicket side) t a=some f ∧ Halted (processMomentPairTicket side) f ∧
      ((a.memory (a.indices 192460)=0 ∧ t≤35 ∧ MomentTicketBitState a 0 f) ∨
       (a.memory (a.indices 192460)=1 ∧ FirstCellRank x g j ∧ sourceKey (cellWidth g) (x rep)=J ∧
       t≤coarseMemberCost top k (r*s) (occupiedDegree x g j) ∧
       @GuardedTicketOutput k (occupiedDegree x g j) (r*s) g j.val h i.val F V (fun i j=>G i j) ((2:ℝ)^p)⁻¹ a f)):=by
  classical
  intro k j J F V G
  obtain ⟨flag,meaning⟩:=ticket_at_origin ticket
  rcases flag with no|yes
  · obtain ⟨t,f,go,hf,fee,out⟩:=guarded_moment_ticket_off (activeMomentPair side) a pc no
    exact ⟨t,f,go,hf,Or.inl ⟨no,fee,out⟩⟩
  · obtain ⟨l,first,key,word,eq⟩:=meaning yes
    change j=l at eq
    subst l
    have roomR:(g*(n-d)+j.val)*(r*s)+r*s≤a.indices 192101:=by
      have inside:g*(n-d)+j.val+1≤(g+1)*(n-d):=by have:=j.isLt;change j.val<n-d at this;rw [Nat.add_mul,Nat.one_mul];omega
      have scaled:=Nat.mul_le_mul_right (r*s) inside
      rw [Nat.add_mul,Nat.one_mul] at scaled
      exact scaled.trans rows
    obtain ⟨t,f,go,hf,fee,out⟩:=process_active_ticket bk hist last final same h0 g0 i j ic first depth rep active key ctl yes word
      cached n1 unit pc positive roomR cols room previous current frozen
    let w:=bk.record g g0 j first
    have volume:w.cols.length=occupiedDegree x g j:=by simpa [occupiedDegree,first] using cached_cell_count w
    have jl:=Nat.clog_mono_right 2 (Nat.add_le_add_right j.isLt.le 1)
    have cp:w.colPtr≤top:=by have:=w.packed.colLive;omega
    have pr:=Nat.clog_mono_right 2 (Nat.add_le_add_right cp 1)
    have ct: w.cols.length≤k :=(cached_cell_count w).trans_le (cached_cell_count_le x g _)
    have cr:=Nat.clog_mono_right 2 (Nat.add_le_add_right ct 1)
    change t≤109+11*Nat.clog 2 (j.val+1)+11*Nat.clog 2 (w.colPtr+1)+11*Nat.clog 2 (w.cols.length+1)+
      ((r*s)*(r*s))*(w.cols.length+1)*(111+22*Nat.clog 2 (k+1))+8*(r*s)+3 at fee
    refine ⟨t,f,go,hf,Or.inr ⟨yes,first,key,?_,?_⟩⟩
    · unfold coarseMemberCost;rw [←volume];omega
    · rw [←volume];exact out
end NLARootBatch.MomentGeometry
end
