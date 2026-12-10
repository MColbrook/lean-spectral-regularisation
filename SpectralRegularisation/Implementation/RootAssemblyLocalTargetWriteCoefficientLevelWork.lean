module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetCoefficientLevelRouteWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLANaturalIndexCode NLABalancedRecoveryStageSequence
def coefficientLevelStep(side:Bool):=sequenceProgram (program coefficientLevelArgs) (sequenceProgram (LevelCoefficients side) advanceSpatialLevel)
def coefficientStepI (j:ℕ):Prop:=routeLevelKept j ∧ coeffKept j ∧ j∉[190521,190529,190345]
def coefficientStepR (j:ℕ):Prop:=candidateBlockRKept j ∧ j≠190368
instance(j:ℕ):Decidable (coefficientStepI j):=inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance(j:ℕ):Decidable (coefficientStepR j):=inferInstanceAs (Decidable (_ ∧ _))
theorem write_coefficient_level {n r k T h s M:ℕ}(side:Bool)(x:Fin k→ℂ)(cf:Fin r→ℂ)(z:ℂ)(tgt:Fin n)
    (key:ℕ→GridKey)(a:MachineState)(pc:a.pc=0)(level:a.indices 190345=h)(radix:a.registers 190368=(2:ℝ)^h)
    (records:∀ j,j<1681 → StoredCandidate x (if side then star z else z) T h (key j) (a.indices 193170+4*(h*1681+j)) a.memory)
    (terms:a.indices 190379=s)(maximum:a.indices 191410=M)(rank:a.indices (savedLowRank side)=r)
    (dim:a.indices 180000=n)(atT:a.indices 190453=tgt.val)
    (poleRoom:a.indices 113707+2*n≤a.indices 193229)(cfRoom:a.indices (savedLowRank side+4)+2*(r*n)≤a.indices 193229)
    (workspace:levelOutput (a.indices 193229) M s (h+1)≤a.indices 193170)
    (node:NLAPolynomialDegree.readComplex a.memory (a.indices 113707) tgt.val=z)
    (coef:∀ j:Fin r,NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank side+4)) (j.val*n+tgt.val)=cf j):
    let B:=levelOutput (a.indices 193229) M s
    ∃ t f, execute (coefficientLevelStep side) t a=some f ∧ Halted (coefficientLevelStep side) f ∧
      t≤1681*(M*(14*s+67)+55+11*Nat.clog 2 (k+1))+18 ∧ f.indices 190345=h+1 ∧
      f.registers 190368=(2:ℝ)^(h+1) ∧
      (∀ j,j<1681 → ∀ i,i<M → ∀ e,e<s → NLAPolynomialDegree.readComplex f.memory (blockOffset (B h) j M s+2*(i*s)) e=
        paddedCoefficient x cf (if side then star z else z) T h (key j) i e) ∧
      (∀ y,y<B h ∨ B (h+1)≤y → f.memory y=a.memory y) ∧
      (∀ q,coefficientStepI q → f.indices q=a.indices q) ∧ ∀ q,coefficientStepR q → f.registers q=a.registers q:=by
  intro B
  change B (h+1)≤a.indices 193170 at workspace
  have start:=program_correct coefficientLevelArgs a pc
  let c:MachineState:={run coefficientLevelArgs a with pc:=0}
  obtain ⟨zero,count,raw,dst,ci⟩:=route_coefficient_level a
  change c.indices 191401=0 at zero
  change c.indices 193225=1681 at count
  change c.indices 191400=_ at raw
  change c.indices 191420=_ at dst
  change ∀ j,routeLevelKept j → c.indices j=a.indices j at ci
  rw [level] at raw
  rw [level,maximum,terms] at dst
  have cm:c.memory=a.memory:=run_memory _ _
  have cr:c.registers=a.registers:=run_reals _ _
  generalize stateEq:c=d at zero count raw dst ci cm cr
  have dpc:d.pc=0:=by rw [←stateEq]
  have rwds:∀ j,j<1681 → StoredCandidate x (if side then star z else z) T h (key j) (d.indices 191400+4*j) d.memory:=by
    intro j bound;rw [raw,cm,show a.indices 193170+4*(h*1681)+4*j=a.indices 193170+4*(h*1681+j) by ring];exact records j bound
  have endPtr:blockOffset (d.indices 191420) 1681 M s=B (h+1):=by rw [dst];dsimp [blockOffset,B,levelOutput];ring
  have low:a.indices 193229≤d.indices 191420:=by rw [dst];dsimp [levelOutput];omega
  have nodes:d.indices 113707=a.indices 113707:=ci _ (by decide)
  have co:d.indices (savedLowRank side+4)=a.indices (savedLowRank side+4):=ci _ (by cases side <;>decide)
  obtain ⟨u,b,ex,hb,price,_,written,mem,idx,regs⟩:=level_coefficients side x cf z tgt key d dpc zero count
    ((congrFun cr _).trans radix) rwds ((ci _ (by decide)).trans terms) ((ci _ (by decide)).trans maximum)
    ((ci _ (by cases side <;>decide)).trans rank) ((ci _ (by decide)).trans dim) ((ci _ (by decide)).trans atT)
    (by rw [nodes];exact poleRoom.trans low) (by rw [co];exact cfRoom.trans low)
    (by rw [endPtr,raw];omega) (by rw [cm,nodes];exact node) (by rw [cm,co];exact coef)
  obtain ⟨advance,hf,_,next,dbl,bm,bi,br⟩:=advance_spatial_level b
  have run:=execute_sequence _ _ _ _ _ _ _ ex hb advance
  rw [←stateEq] at run
  have ready:=execute_sequence _ _ _ _ _ _ _ start.1 start.2.1 run
  refine ⟨_,_,ready,halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,?_,?_,?_,?_,?_,?_⟩
  · change 10+1+(u+1+5)≤_;omega
  · exact next.trans (congrArg (·+1) ((idx _ (by decide)).trans ((ci _ (by decide)).trans level)))
  · change (spatialNextState b).registers 190368=_
    rw [dbl,regs _ (by decide),congrFun cr _,radix,pow_succ];ring
  · intro j bound i lim e exp
    change NLAPolynomialDegree.readComplex (spatialNextState b).memory _ _=_
    rw [bm,←show d.indices 191420=B h from dst];exact written j bound i lim e exp
  · intro y outside
    change (spatialNextState b).memory y=a.memory y
    exact (congrFun bm y).trans ((mem y (by change y<d.indices 191420 ∨ blockOffset (d.indices 191420) 1681 M s≤y;rw [endPtr,show d.indices 191420=B h from dst];exact outside)).trans (congrFun cm y))
  · intro q ok;exact (bi q ok.2.2).trans ((idx q ok.2.1).trans (ci q ok.1))
  · intro q ok;exact (br q ok.2).trans ((regs q ok.1).trans (congrFun cr q))
end NLARootBatch.LocalTarget
end
