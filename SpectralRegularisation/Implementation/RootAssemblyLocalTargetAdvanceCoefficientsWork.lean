module

public import SpectralRegularisation.Implementation.RootBatchReferenceStoredCandidateCoefficientsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAdvanceColumnWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLABalancedRecoveryStageSequence NLANaturalIndexCode
def coeffKept(q:ℕ):Prop:=candidateBlockIKept q ∧ q≠191401 ∧ q≠193156
instance(q:ℕ):Decidable (coeffKept q):=inferInstanceAs (Decidable (_ ∧ _ ∧ _))
def nextTargetCoefficients(side:Bool):=sequenceProgram (storedCandidateCoefficients side) (program (bumpLocal 191401))
theorem next_target_coefficients {n r k T h s M:ℕ}(side:Bool)(x:Fin k→ℂ)(c:Fin r→ℂ)(z:ℂ)(target:Fin n)
    (I:GridKey)(a:MachineState)(pc:a.pc=0)(radix:a.registers 190368=(2:ℝ)^h)
    (record:StoredCandidate x (if side then star z else z) T h I (a.indices 191400+4*a.indices 191401) a.memory)
    (terms:a.indices 190379=s)(maximum:a.indices 191410=M)(rank:a.indices (savedLowRank side)=r)
    (dim:a.indices 180000=n)(atT:a.indices 190453=target.val)
    (poleRoom:a.indices 113707+2*n≤a.indices 191420)(cfRoom:a.indices (savedLowRank side+4)+2*(r*n)≤a.indices 191420)
    (node:NLAPolynomialDegree.readComplex a.memory (a.indices 113707) target.val=z)
    (coef:∀ i:Fin r,NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank side+4)) (i.val*n+target.val)=c i):
    let B:=blockOffset (a.indices 191420) (a.indices 191401) M s
    ∃ t f,execute (nextTargetCoefficients side) t a=some f ∧ Halted (nextTargetCoefficients side) f ∧
      t≤M*(14*s+67)+53+11*Nat.clog 2 (k+1) ∧ f.indices 191401=a.indices 191401+1 ∧
      (∀ i,i<M → ∀ e,e<s → NLAPolynomialDegree.readComplex f.memory (B+2*(i*s)) e=
        paddedCoefficient x c (if side then star z else z) T h I i e) ∧
      (∀ y,y<B ∨ B+2*(M*s)≤y → f.memory y=a.memory y) ∧
      (∀ q,coeffKept q → f.indices q=a.indices q) ∧ ∀ q,candidateBlockRKept q → f.registers q=a.registers q:=by
  intro B
  obtain ⟨t,b,_,_,ex,hb,price,_,_,_,words,memory,idx,reg⟩:=stored_candidate_coefficients side x c z target I a pc radix record
    terms maximum rank dim atT poleRoom cfRoom node coef
  let d:MachineState:={b with pc:=0}
  have endStep:=program_correct (bumpLocal 191401) d rfl
  obtain ⟨up,other⟩:=bump_local (a:=d) 191401 (by decide)
  have same:(run (bumpLocal 191401) d).memory=b.memory:=run_memory _ _
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ex hb endStep.1,halted_sequence _ _ _ endStep.2.1,by change t+1+2≤_;omega,
    up.trans (congrArg (·+1) (idx _ (by decide))),?_,fun y out=>(congrFun same y).trans (memory y out),
    fun q ok=>(other q ok.2.1 ok.2.2).trans (idx q ok.1),fun q ok=>(congrFun (run_reals (bumpLocal 191401) d) q).trans (reg q ok)⟩
  intro i hi e he;change NLAPolynomialDegree.readComplex (run _ _).memory _ _=_;rw [same];exact words i hi e he
end NLARootBatch.LocalTarget
end
