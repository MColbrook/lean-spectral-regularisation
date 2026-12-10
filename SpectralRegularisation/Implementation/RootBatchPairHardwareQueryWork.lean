module

public import SpectralRegularisation.Implementation.RootBatchPairTargetAddressWork
public import SpectralRegularisation.Implementation.RootBatchMeasuredPairOfProductsWork
public import SpectralRegularisation.Implementation.RootBatchPairPublishNegatedWordWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 1650000
namespace NLARootBatch.Pairing
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLAResolventVectorAccuracy
  NLAResolventVectorAlgebra NLAResolventVectorDerivatives NLARootGeneralCandidate
  NLABalancedRecoveryStageSequence NLANaturalIndexCode NLAGeneralRectangularProductWords
def onePairQuery:=sequenceProgram (program queryAddressArgs) (sequenceProgram bothProducts publishNegated)
def rowStart (base width i:ℕ):ℕ:=base+2*(i*width)
structure PairTableScene {n r s:ℕ} (D:SourceData n r s) (z:Fin n→ℂ) (pick:Selected D z) (a:MachineState):Prop where
  rightRank:a.indices 187201=r
  leftRank:a.indices 187202=s
  leftLive:a.indices 187205+2*(n*s)≤a.indices 187206
  rightLive:a.indices 187203+2*(n*r)≤a.indices 187206
  jetLive:a.indices 187204+2*(n*(s*r))≤a.indices 187206
  arena:a.indices 187206+2*n≤a.indices 31
  left:∀ (i:Fin n) (α:Fin s),NLAPolynomialDegree.readComplex a.memory (a.indices 187205) (i.val*s+α.val)=
    (leftSmall D.eigenvals (z i) D.Q D.F D.S).adjugate (pick.lr i) α
  right:∀ (i:Fin n) (β:Fin r),NLAPolynomialDegree.readComplex a.memory (a.indices 187203) (i.val*r+β.val)=
    (rightSmall D.eigenvals (z i) D.Q D.F D.S).adjugate β (pick.rc i)
  jet:∀ (i:Fin n) (α:Fin s) (β:Fin r),NLAPolynomialDegree.readComplex a.memory (a.indices 187204) (i.val*(s*r)+(α.val*r+β.val))=
    interactionDerivative D.eigenvals (z i) D.Q D.S α β
theorem one_row_ends {i n w base lim:ℕ} (hi:i<n) (live:base+2*(n*w)≤lim):rowStart base w i+2*w≤lim:=by
  have bound:=Nat.mul_le_mul_right w (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at bound;unfold rowStart;omega
theorem hardware_pair_query {n r s:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {pick:Selected D z}
    {a:MachineState} (pc:a.pc=0) (scene:PairTableScene D z pick a) (i:Fin n) (atrow:a.indices 187207=i.val):
    ∃ t f,execute onePairQuery t a=some f ∧ Halted onePairQuery f ∧ t≤100*(r+1)*(s+1)+28 ∧
      NLAPolynomialDegree.readComplex f.memory (a.indices 187206) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i) ∧
      f.indices 187207=i.val+1 ∧
      (∀ x,x<a.indices 31 → (x<a.indices 187206+2*i.val ∨ a.indices 187206+2*i.val+2≤x) → f.memory x=a.memory x) ∧
      (∀ k,47200≤k → k∉[187213,187214,187215,187220,187221,187222,187207] → f.indices k=a.indices k) ∧
      ∀ k,8≤k → f.registers k=a.registers k:=by
  obtain ⟨b,ini,si,mem,regs,rows,ix⟩:=target_addresses a pc
  let c:={b with pc:=0}
  have prior:a.indices 187206≤a.indices 31:=(Nat.le_add_right _ _).trans scene.arena
  have ll:c.indices 187213=rowStart (a.indices 187205) s i.val:=by rw [show c.indices 187213=_ from rows.left,atrow,scene.leftRank];rfl
  have jj:c.indices 187214=rowStart (a.indices 187204) (s*r) i.val:=by rw [show c.indices 187214=_ from rows.deriv,atrow,scene.leftRank,scene.rightRank];rfl
  have rr:c.indices 187215=rowStart (a.indices 187203) r i.val:=by rw [show c.indices 187215=_ from rows.right,atrow,scene.rightRank];rfl
  have wk:c.indices 187220=a.indices 31:=rows.work
  have dst:c.indices 187221=a.indices 31+2*r:=rows.scalar.trans (by rw [scene.rightRank])
  have out:c.indices 187222=a.indices 187206+2*i.val:=rows.output.trans (by rw [atrow])
  have rj:c.indices 187201=r:=(ix _ (by decide) (by decide)).trans scene.rightRank
  have sj:c.indices 187202=s:=(ix _ (by decide) (by decide)).trans scene.leftRank
  have mc:c.memory=a.memory:=mem
  obtain ⟨v,d,prod,sp,time,neg,frame,idp,rep⟩:=both_product_stages D (z i) (pick.rc i) (pick.lr i) c rfl rj sj
    (by rw [ll,wk];exact (one_row_ends i.isLt scene.leftLive).trans prior)
    (by rw [jj,wk,Nat.mul_assoc];exact (one_row_ends i.isLt scene.jetLive).trans prior)
    (by rw [rr,wk];exact (one_row_ends i.isLt scene.rightLive).trans prior) (by rw [wk,dst])
    (fun α=>by rw [ll,mc,rowStart,read_shift];exact scene.left i α)
    (fun α β=>by rw [jj,mc,rowStart,read_shift];exact scene.jet i α β)
    (fun β=>by rw [rr,mc,rowStart,read_shift];exact scene.right i β)
  let e:={d with pc:=0}
  obtain ⟨f,pub,stop,setval,inc,rest,ip,rp⟩:=publish_negated e rfl
  have o:e.indices 187222=a.indices 187206+2*i.val:=(idp _ (by decide)).trans out
  have sc:e.indices 187221=c.indices 187221:=idp _ (by decide)
  have vneg:-scalarWord e=sourcePairing D (z i) (pick.rc i) (pick.lr i):=by
    unfold scalarWord;rw [sc];exact neg
  have counter:e.indices 187207=i.val:=(idp _ (by decide)).trans ((ix _ (by decide) (by decide)).trans atrow)
  have chain:=execute_sequence _ _ _ _ _ _ _ prod sp pub
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ini si chain,halted_sequence _ _ _ (halted_sequence _ _ _ stop),
    by change 15+1+(v+1+11)≤_;omega,?_,inc.trans (by rw [counter]),?_,?_,?_⟩
  · change NLAPolynomialDegree.readComplex f.memory (a.indices 187206) i.val=_
    rw [o,read_shift,Nat.add_zero] at setval
    exact setval.trans vneg
  · intro x htop ext
    exact (rest x (by rw [o];exact ext)).trans ((frame x (wk.symm ▸ htop)).trans (congrFun mem x))
  · intro k hk skip
    have ne:k≠187207:=by intro eq;subst k;exact skip (by decide)
    have keep:k∉[187213,187214,187215,187220,187221,187222]:=by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at skip ⊢;tauto
    exact (ip k (by omega) ne).trans ((idp k hk).trans (ix k (by omega) keep))
  · intro k hk;exact (rp k (by omega)).trans ((rep k hk).trans (congrFun regs k))
end NLARootBatch.Pairing
end
