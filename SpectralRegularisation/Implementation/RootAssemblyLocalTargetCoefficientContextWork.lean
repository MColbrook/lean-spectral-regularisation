module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetWriteCoefficientLevelWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction
structure CoefficientContext {n r k:ℕ}(side:Bool)(x:Fin k→ℂ)(cf:Fin r→ℂ)(z:ℂ)(tgt:Fin n)(T M s out raw:ℕ)
    (key:ℕ→ℕ→GridKey)(a:MachineState):Prop where
  terms:a.indices 190379=s
  maximum:a.indices 191410=M
  rank:a.indices (savedLowRank side)=r
  dim:a.indices 180000=n
  target:a.indices 190453=tgt.val
  outPtr:a.indices 193229=out
  rawPtr:a.indices 193170=raw
  room:levelOutput out M s (T+1)≤raw
  nodesBefore:a.indices 113707+2*n≤out
  coefficientsBefore:a.indices (savedLowRank side+4)+2*(r*n)≤out
  node:NLAPolynomialDegree.readComplex a.memory (a.indices 113707) tgt.val=z
  cofactor:∀ j:Fin r,NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank side+4)) (j.val*n+tgt.val)=cf j
  records:∀ h,h≤T → ∀ j,j<1681 → StoredCandidate x (if side then star z else z) T h (key h j) (raw+4*(h*1681+j)) a.memory
theorem level_output_mono {out M s i j:ℕ}(le:i≤j):levelOutput out M s i≤levelOutput out M s j:=by
  unfold levelOutput;gcongr
theorem CoefficientContext.transfer {n r k T M s out raw:ℕ}{side:Bool}{x:Fin k→ℂ}{cf:Fin r→ℂ}{z:ℂ}{tgt:Fin n}
    {key:ℕ→ℕ→GridKey}{a f:MachineState}(v:CoefficientContext side x cf z tgt T M s out raw key a)
    (ix:∀ j,coefficientStepI j → f.indices j=a.indices j)
    (frame:∀ y,y<out ∨ raw≤y → f.memory y=a.memory y):
    CoefficientContext side x cf z tgt T M s out raw key f:=by
  have nPtr:=ix 113707 (by decide)
  have cPtr:=ix (savedLowRank side+4) (by cases side <;>decide)
  refine ⟨(ix _ (by decide)).trans v.terms,(ix _ (by decide)).trans v.maximum,(ix _ (by cases side <;>decide)).trans v.rank,
    (ix _ (by decide)).trans v.dim,(ix _ (by decide)).trans v.target,(ix _ (by decide)).trans v.outPtr,(ix _ (by decide)).trans v.rawPtr,
    v.room,by rw [nPtr];exact v.nodesBefore,by rw [cPtr];exact v.coefficientsBefore,?_,?_,?_⟩
  · rw [nPtr,read_below out _ _ (by have:=v.nodesBefore;have:=tgt.isLt;omega) (fun y small=>frame y (Or.inl small))]
    exact v.node
  · intro j
    have row:=Nat.mul_le_mul_right n j.isLt;rw [Nat.succ_mul] at row
    rw [cPtr,read_below out _ _ (by have:=v.coefficientsBefore;have:=tgt.isLt;omega) (fun y small=>frame y (Or.inl small))]
    exact v.cofactor j
  · intro h bound j small;apply (v.records h bound j small).copy
    intro y lo _;exact frame y (Or.inr (by omega))
theorem context_write_coefficient_level {n r k T M s out raw h:ℕ}{side:Bool}{x:Fin k→ℂ}{cf:Fin r→ℂ}{z:ℂ}{tgt:Fin n}
    {key:ℕ→ℕ→GridKey}(a:MachineState)(pc:a.pc=0)(v:CoefficientContext side x cf z tgt T M s out raw key a)
    (bound:h≤T)(level:a.indices 190345=h)(radix:a.registers 190368=(2:ℝ)^h):
    let B:=levelOutput out M s
    ∃ t f,execute (coefficientLevelStep side) t a=some f ∧ Halted (coefficientLevelStep side) f ∧
      t≤1681*(M*(14*s+67)+55+11*Nat.clog 2 (k+1))+18 ∧ f.indices 190345=h+1 ∧ f.registers 190368=(2:ℝ)^(h+1) ∧
      CoefficientContext side x cf z tgt T M s out raw key f ∧
      (∀ j,j<1681 → ∀ i,i<M → ∀ e,e<s → NLAPolynomialDegree.readComplex f.memory (blockOffset (B h) j M s+2*(i*s)) e=
        paddedCoefficient x cf (if side then star z else z) T h (key h j) i e) ∧
      (∀ y,y<B h ∨ B (h+1)≤y → f.memory y=a.memory y) ∧
      (∀ j,coefficientStepI j → f.indices j=a.indices j) ∧ ∀ j,coefficientStepR j → f.registers j=a.registers j:=by
  intro B
  have room:B (h+1)≤raw:=(level_output_mono (Nat.succ_le_succ bound)).trans v.room
  obtain ⟨t,f,op,hf,price,inc,dbl,words,frame,ix,re⟩:=write_coefficient_level side x cf z tgt (key h) a pc level radix
    (by rw [v.rawPtr];exact v.records h bound) v.terms v.maximum v.rank v.dim v.target (by rw [v.outPtr];exact v.nodesBefore)
    (by rw [v.outPtr];exact v.coefficientsBefore) (by rw [v.outPtr,v.rawPtr];exact room) v.node v.cofactor
  rw [v.outPtr] at words frame
  refine ⟨t,f,op,hf,price,inc,dbl,v.transfer ix ?_,words,frame,ix,re⟩
  intro y outside
  have grow:out≤B h:=by dsimp [B,levelOutput];omega
  apply frame y;change y<B h ∨ B (h+1)≤y;omega
end NLARootBatch.LocalTarget
end
