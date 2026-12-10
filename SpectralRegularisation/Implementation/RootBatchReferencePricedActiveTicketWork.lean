module

public import SpectralRegularisation.Implementation.RootBatchReferenceActualActiveTicketWork
public import SpectralRegularisation.Implementation.RootBatchMomentWholeBlockPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open NLABalancedRecoveryStageSequence DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed

def measuredPairAddress (base D k q g j h i alpha beta:ℕ):ℕ:=base+2*((((g*k+j)*q+alpha)*D)+((h*k+i)*q+beta))
def ActiveTicketOutput {k m q:ℕ}(g j h i:ℕ)(F V:Fin q→Fin k→ℂ)(G:Fin k→Fin k→ℂ)(eps:ℝ)(a f:MachineState):Prop:=
  ∃ c:MachineState,c.memory=a.memory ∧ (∀ z,ticketFetchKept z → c.indices z=a.indices z) ∧
    MomentBlockPrefix c m q (blockFWords c) (blockXWords c) q f ∧
    (∀ alpha beta:ℕ,momentBlockAddress c alpha beta=measuredPairAddress (a.indices 192100) (a.indices 192101) k q g j h i alpha beta) ∧
    ∀ alpha beta:Fin q,‖NLAPolynomialDegree.readComplex f.memory (momentBlockAddress c alpha.val beta.val) 0-
      (∑ y,∑ t,star (F alpha y)*G y t*V beta t)‖≤128*(k:ℝ)^2*eps
theorem active_ticket_output_pc {k m q g j h i:ℕ}{F V:Fin q→Fin k→ℂ}{G:Fin k→Fin k→ℂ}{eps:ℝ}{a f:MachineState}
    (ready:@ActiveTicketOutput k m q g j h i F V G eps a f)(pc:ℕ):@ActiveTicketOutput k m q g j h i F V G eps a {f with pc:=pc}:=by
  obtain ⟨c,mem,idx,out,address,values⟩:=ready
  exact ⟨c,mem,idx,⟨out.count,out.front,out.indices,out.registers,out.outside,out.retained,out.done⟩,address,values⟩
theorem priced_active_ticket {n d p floor top start T r s B E h g:ℕ} {side:Bool} {x:Fin (n-d)→ℂ}
    {U:Fin (n-d)→Fin r→ℂ} {R:ℕ→ℕ→ℂ} {seed features old a:MachineState}
    (bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed) (hist:FeaturePrefix bk (T+1) 0 features)
    (last:E=B+featureSlabSize T (n-d) (r*s)) (final:old.indices 31=productSlabEnd E (n-d) (r*s) (T+1))
    (same:∀ z,z<E → old.memory z=features.memory z) (h0:h<T+1)(g0:g<T+1)
    (i j:Fin (n-d)) (ic:FirstCellRank x h i) (jc:FirstCellRank x g j) 
    (depth:h≤g) (rep:Fin (n-d))
    (active:rep∈(bk.record h h0 i ic).rows) (src:sourceKey (cellWidth g) (x rep)=sortedRankCell x g j)
    (ctl:ActivePairControls a side (n-d) (r*s) (seed.indices (gramDirectoryPort side)) h i.val g B E
      (bk.record h h0 i ic).cols.length (bk.record h h0 i ic).rows.length (bk.record h h0 i ic).invPtr)
    (ticket:a.memory (a.indices 192460+1)=(j.val:ℝ))
    (cached:ComputedColumns p floor (descriptorAddress (seed.indices (gramDirectoryPort side)) (n-d) h i.val) E (r*s) h (r*s) i
      (bk.record h h0 i ic) (fun b z=>NLAPolynomialDegree.readComplex features.memory (featureSlabSlot B (n-d) (r*s) h i.val) (z*(r*s)+b)) old)
    (n1:1≤n)(unit:∀ c,(∑ z,Complex.normSq (U z c))≤1) (pc:a.pc=0)(positive:0<a.indices 192101)
    (rows:(g*(n-d)+j.val)*(r*s)+r*s≤a.indices 192101)(cols:(h*(n-d)+i.val)*(r*s)+r*s≤a.indices 192101)
    (room:a.indices 192100+2*(a.indices 192101)^2≤a.indices 31)
    (previous:old.indices 31≤a.indices 192100) (current:a.indices 192100≤a.indices 31) (frozen:∀ z,z<old.indices 31 → a.memory z=old.memory z):
    let J:=bk.record g g0 j jc
    let q:=r*s
    let F:=fun a:Fin q=>cellFeature x U g (sortedRankCell x g j) (splitTaylor a).1 (splitTaylor a).2.val
    let V:=fun b:Fin q=>cellFeature x U h (sortedRankCell x h i) (splitTaylor b).1 (splitTaylor b).2.val
    let G:=(tailMatrix d n R)ᴴ*tailMatrix d n R
    ∃ t f,execute (activeMomentPair side) t a=some f ∧ Halted (activeMomentPair side) f ∧
      t≤73+11*Nat.clog 2 (j.val+1)+11*Nat.clog 2 (J.colPtr+1)+11*Nat.clog 2 (J.cols.length+1)+
         (q*q)*(J.cols.length+1)*(111+22*Nat.clog 2 ((n-d)+1))+8*q+3 ∧
      @ActiveTicketOutput (n-d) J.cols.length q g j.val h i.val F V (fun i j=>G i j) ((2:ℝ)^p)⁻¹ a f:=by
  classical
  intro J q F V G
  obtain ⟨t,f,c,run,hf,bill,mem,idx,out,address,small,values⟩:=active_ticket_from_computed_tables bk hist last final same h0 g0
    i j ic jc depth rep active src ctl ticket cached n1 unit pc positive rows cols room previous current frozen
  have price:q*(momentBlockFee J.cols.length q (blockLabels c) (blockPositions c)+2)+3≤
      (q*q)*(J.cols.length+1)*(111+22*Nat.clog 2 ((n-d)+1))+8*q+3:=by
    by_cases zero:q=0
    · simp [zero]
    · have pos:0<r*s:=by change 0<q;omega
      exact moment_whole_block_price_bound J.cols.length (n-d) q _ _ (fun z fit=>(small z fit pos).1) (fun z fit=>(small z fit pos).2)
  change t≤73+11*Nat.clog 2 (j.val+1)+11*Nat.clog 2 (J.colPtr+1)+11*Nat.clog 2 (J.cols.length+1)+
    q*(momentBlockFee J.cols.length q (blockLabels c) (blockPositions c)+2)+3 at bill
  exact ⟨t,f,run,hf,by omega,c,mem,idx,out,address,values⟩
end NLARootBatch.MomentGeometry
end
