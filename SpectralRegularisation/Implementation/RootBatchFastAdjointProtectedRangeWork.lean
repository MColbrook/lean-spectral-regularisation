module

public import SpectralRegularisation.Implementation.RootBatchFastCofactorAdjointSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1550000
namespace NLARootBatch.Pairing
open Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors NLAFFTClientResolventStoredSourceData
  NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.FactoredPerturbation NLAFFTClientCauchyDenseCanonicalData NLAGeneralRectangularProductWords
private theorem moved_source {n r l:ℕ} {D:SourceData n r l} {z:Fin n→ℂ} {a:MachineState}
    (s:CallSource D z a) (k:ℕ):CallSource D z (relocateState k a):=⟨s.order,s.right,s.left,s.lambda,s.q,s.f,s.sh,s.queries,s.words,s.target⟩
private theorem adjoint_shape {n l rows cols u v:ℕ} {m m':ℕ→ℝ} (D:Matrix (Fin n) (Fin l) ℂ)
    (hn:rows=n) (hl:cols=l) (source:rawMatrix m u n l=D) (physical:rawMatrix m' v cols rows=(rawMatrix m u rows cols)ᴴ):
    rawMatrix m' v l n=Dᴴ:=by subst rows;subst cols;rw [physical,source]
theorem actual_fast_adjoint_source_protected {n r l X W:ℕ} (D:SourceData n r l) (z:Fin n→ℂ) (a:MachineState) (pc:a.pc=0)
    (n0:a.indices 180000=n) (r0:a.indices 181210=r) (l0:a.indices 181211=l)
    (stored:Stored D (a.indices 120004) (a.indices 181212) (a.indices 17) (a.indices 181213) X W a)
    (live:Live n r l (a.indices 120004) (a.indices 181212) (a.indices 17) (a.indices 181213) (a.indices 113707) X W (a.indices 31))
    (nodes:vectorWords n a.memory (a.indices 113707)=z):
    ∃ t f,execute fastInitialAdjoint t a=some f ∧ Halted fastInitialAdjoint f ∧ t≤NLALocalIterationLowAdjointProgram.clock n l+30 ∧
      CallSource D z f ∧ a.indices 31≤f.indices 31 ∧ (∀ x,x<a.indices 31 → f.memory x=a.memory x) ∧
      f.indices 181210=r ∧ f.indices 181211=l ∧ ∀ k,185000≤k → (k<187170 ∨ 187202<k) → f.indices k=a.indices k:=by
  obtain ⟨b,setup,hb,mem,rr,P,idx⟩:=enter_fast_adjoint a pc
  let c:={b with pc:=0}
  have cm:c.memory=a.memory:=mem
  have cf:c.indices 31=a.indices 31:=idx _ (by decide)
  have rn:c.indices 184100=n:=P.rows.trans n0
  have cl:c.indices 184101=l:=P.cols.trans l0
  have source:c.indices 184102=a.indices 181213:=P.source
  obtain ⟨u,h,adj,ha,price,sh,start,raw,oldMem,ix⟩:=fresh_adjoint c rfl (by rw [source,rn,cl,cf,←Nat.mul_assoc];exact live.leftFactor)
  simp only [rn,cl,cf] at price sh start oldMem raw
  have area:a.indices 31≤h.indices 31:=by rw [start];unfold adjointEnd adjointDest;omega
  have extent:h.indices 184103+2*(l*n)≤h.indices 31:=by rw [sh,start];unfold adjointEnd;rw [Nat.mul_comm l n,Nat.mul_assoc]
  obtain ⟨f,finish,hf,fm,_,addr,fi⟩:=finish_fast_adjoint {h with pc:=0} rfl
  have ft:f.indices 31=h.indices 31:=fi _ (by decide) (by decide)
  have big(k:ℕ)(hi:120000≤k)(few:k∉[184103,184104,184110,184111,184112,184113,184114,187172]):f.indices k=b.indices k:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at few
    exact (fi k (by omega) (by omega)).trans (ix k hi (by simp [adjointArgs,destination];omega))
  have key(k:ℕ)(keep:k∈[187200,187201,187202,187170,187171,187173]):f.indices k=b.indices k:=by
    apply big <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at keep ⊢ <;> omega
  have zp:f.indices 113707=a.indices 113707:=(fi _ (by decide) (by decide)).trans ((adjoint_keeps_queries adj).trans (idx _ (by decide)))
  have old (x:ℕ) (hx:x<a.indices 31):f.memory x=a.memory x:=(congrFun fm x).trans ((oldMem x hx).trans (congrFun cm x))
  have S:CallSource D z f:=by
    have la: f.indices 187170=a.indices 120004:=(key _ (by decide)).trans P.pole
    have qa: f.indices 187171=a.indices 181212:=(key _ (by decide)).trans P.q
    have fa: f.indices 187173=a.indices 17:=(key _ (by decide)).trans P.f
    refine ⟨(key _ (by decide)).trans (P.order.trans n0),(key _ (by decide)).trans (P.r.trans r0),(key _ (by decide)).trans (P.s.trans l0),
      la.symm ▸ live.nodes.trans (ft.symm ▸ area),?_,?_,?_,zp.symm ▸ live.query.trans (ft.symm ▸ area),?_,?_⟩
    · rw [qa,←Nat.mul_assoc,ft];exact live.q.trans area
    · rw [fa,←Nat.mul_assoc,ft];exact live.f.trans area
    · rw [addr,ft];exact extent
    · rw [la,qa,fa,addr];constructor
      · funext i;exact (read_prefix _ _ _ _ _ old (by have:=live.nodes;have:=i.isLt;omega)).trans (congrFun stored.nodes i)
      · funext i j;apply Eq.trans _ (congrFun (congrFun stored.q i) j);apply read_prefix _ _ _ _ _ old
        exact (left_end _ n r _ _ i.isLt j.isLt).trans live.q
      · funext i j;apply Eq.trans _ (congrFun (congrFun stored.f i) j);apply read_prefix _ _ _ _ _ old
        exact (left_end _ r l _ _ i.isLt j.isLt).trans live.f
      · change rawMatrix f.memory (h.indices 184103) l n=D.Sᴴ
        change f.memory=h.memory at fm;rw [fm]
        exact adjoint_shape D.S rn cl (by rw [source,cm];exact stored.leftFactor) raw
    · rw [zp];funext i;exact (read_prefix _ _ _ _ _ old (by have:=live.query;have:=i.isLt;omega)).trans (congrFun nodes i)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ setup hb (execute_sequence _ _ _ _ _ _ _ adj ha finish),halted_sequence _ _ _ (halted_sequence _ _ _ hf),
    by omega,moved_source (moved_source S _) _,ft.symm ▸ area,old,?_,?_,?_⟩
  · exact (big _ (by decide) (by decide)).trans ((idx _ (by decide)).trans r0)
  · exact (big _ (by decide) (by decide)).trans ((idx _ (by decide)).trans l0)
  · intro k hk skip;apply (big k (by omega) (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega)).trans
    apply idx;simp [cofactorAdjointArgs,destination];omega
end NLARootBatch.Pairing
end
