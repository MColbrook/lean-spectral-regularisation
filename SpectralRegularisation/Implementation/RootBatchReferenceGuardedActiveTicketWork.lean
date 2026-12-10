module

public import SpectralRegularisation.Implementation.RootBatchReferencePricedActiveTicketWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open NLABalancedRecoveryStageSequence DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed
def GuardedTicketOutput {k m q:ℕ}(g j h i:ℕ)(F V:Fin q→Fin k→ℂ)(G:Fin k→Fin k→ℂ)(eps:ℝ)(a f:MachineState):Prop:=
    ∃ b:MachineState,MomentTicketBitState a 1 b ∧ @ActiveTicketOutput k m q g j h i F V G eps {b with pc:=0} f
theorem guarded_ticket_output_pc {k m q g j h i:ℕ}{F V:Fin q→Fin k→ℂ}{G:Fin k→Fin k→ℂ}{eps:ℝ}{a f:MachineState}
    (w:@GuardedTicketOutput k m q g j h i F V G eps a f)(pc:ℕ):@GuardedTicketOutput k m q g j h i F V G eps a {f with pc:=pc}:=by
  obtain ⟨b,stage,result⟩:=w;exact ⟨b,stage,active_ticket_output_pc result pc⟩
theorem active_controls_after_flag {a b:MachineState}{side:Bool}{k q dir h i g F P width rows inv:ℕ}
    (s:MomentTicketBitState a 1 b)(c:ActivePairControls a side k q dir h i g F P width rows inv):
    ActivePairControls {b with pc:=0} side k q dir h i g F P width rows inv:=
  ⟨(s.indices _ (by decide) (by decide)).trans c.dimension,(s.indices _ (by decide) (by decide)).trans c.liveDimension,
   (s.indices _ (by decide) (by decide)).trans c.features,(s.indices _ (by cases side <;> decide) (by cases side <;> decide)).trans c.directory,
   (s.indices _ (by decide) (by decide)).trans c.coarseLevel,(s.indices _ (by decide) (by decide)).trans c.coarseRank,
   (s.indices _ (by decide) (by decide)).trans c.fineLevel,(s.indices _ (by decide) (by decide)).trans c.Fbase,
   (s.indices _ (by decide) (by decide)).trans c.Pbase,(s.indices _ (by decide) (by decide)).trans c.stride,
   (s.indices _ (by decide) (by decide)).trans c.colCount,(s.indices _ (by decide) (by decide)).trans c.rowCount,
   (s.indices _ (by decide) (by decide)).trans c.inverse⟩
theorem process_active_ticket {n d p floor top start T r s B E h g:ℕ} {side:Bool} {x:Fin (n-d)→ℂ}
    {U:Fin (n-d)→Fin r→ℂ} {R:ℕ→ℕ→ℂ} {seed features old a:MachineState}
    (bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed) (hist:FeaturePrefix bk (T+1) 0 features)
    (last:E=B+featureSlabSize T (n-d) (r*s)) (final:old.indices 31=productSlabEnd E (n-d) (r*s) (T+1))
    (same:∀ z,z<E → old.memory z=features.memory z) (h0:h<T+1)(g0:g<T+1)
    (i j:Fin (n-d)) (ic:FirstCellRank x h i) (jc:FirstCellRank x g j) 
    (depth:h≤g) (rep:Fin (n-d))
    (active:rep∈(bk.record h h0 i ic).rows) (src:sourceKey (cellWidth g) (x rep)=sortedRankCell x g j)
    (ctl:ActivePairControls a side (n-d) (r*s) (seed.indices (gramDirectoryPort side)) h i.val g B E
      (bk.record h h0 i ic).cols.length (bk.record h h0 i ic).rows.length (bk.record h h0 i ic).invPtr)
    (activeWord:a.memory (a.indices 192460)=1)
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
    ∃ t f,execute (processMomentPairTicket side) t a=some f ∧ Halted (processMomentPairTicket side) f ∧
      t≤109+11*Nat.clog 2 (j.val+1)+11*Nat.clog 2 (J.colPtr+1)+11*Nat.clog 2 (J.cols.length+1)+
         (q*q)*(J.cols.length+1)*(111+22*Nat.clog 2 ((n-d)+1))+8*q+3 ∧
      @GuardedTicketOutput (n-d) J.cols.length q g j.val h i.val F V (fun i j=>G i j) ((2:ℝ)^p)⁻¹ a f:=by
  classical
  intro J q F V G
  let C:=73+11*Nat.clog 2 (j.val+1)+11*Nat.clog 2 (J.colPtr+1)+11*Nat.clog 2 (J.cols.length+1)+
    (q*q)*(J.cols.length+1)*(111+22*Nat.clog 2 ((n-d)+1))+8*q+3
  let Q:=@GuardedTicketOutput (n-d) J.cols.length q g j.val h i.val F V (fun i j=>G i j) ((2:ℝ)^p)⁻¹ a
  have body(b:MachineState)(s:MomentTicketBitState a 1 b):
      ∃ t f,execute (activeMomentPair side) t {b with pc:=0}=some f ∧ Halted (activeMomentPair side) f ∧ t≤C ∧ Q f:=by
    let b0:MachineState:={b with pc:=0}
    have cap:b0.indices 31=a.indices 31:=s.indices _ (by decide) (by decide)
    have base:b0.indices 192100=a.indices 192100:=s.indices _ (by decide) (by decide)
    have D:b0.indices 192101=a.indices 192101:=s.indices _ (by decide) (by decide)
    have read:b0.memory (b0.indices 192460+1)=(j.val:ℝ):=by
      rw [show b0.indices 192460=a.indices 192460 from s.indices _ (by decide) (by decide),
        show b0.memory=a.memory from s.memory];exact ticket
    have safe(z:ℕ)(lt:z<old.indices 31):b0.memory z=old.memory z:=(congrFun s.memory z).trans (frozen z lt)
    obtain ⟨t,f,trace,hf,fee,ans⟩:=priced_active_ticket (a:=b0) bk hist last final same h0 g0 i j ic jc depth rep active src
      (active_controls_after_flag s ctl) read cached n1 unit rfl (D.symm ▸ positive) (D.symm ▸ rows) (D.symm ▸ cols)
      (by rwa [base,D,cap]) (base.symm ▸ previous) (by rwa [base,cap]) safe
    exact ⟨t,f,trace,hf,fee,b,s,ans⟩
  obtain ⟨t,f,run,hf,cost,out⟩:=guarded_moment_ticket_on _ a pc activeWord C Q (fun _ pc b=>guarded_ticket_output_pc b pc) body
  exact ⟨t,f,run,hf,by dsimp [C] at cost;omega,out⟩
end NLARootBatch.MomentGeometry
end
