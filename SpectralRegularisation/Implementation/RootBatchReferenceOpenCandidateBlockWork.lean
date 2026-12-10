module

public import SpectralRegularisation.Implementation.RootBatchReferenceOpenTargetCandidateWork
public import SpectralRegularisation.Implementation.RootBatchReferenceActiveCandidateDataWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence NLANaturalIndexCode
def startCandidateArgs:List Assignment:=[.literal 190451 0,.mul 191414 191401 191410,.mul 191414 191414 190379,
  .add 191411 191420 191414,.add 191411 191411 191414]
def openCandidateBlock:=sequenceProgram openTargetCandidate (program startCandidateArgs)
def blockOffset (B pos M s:ℕ):ℕ:=B+2*((pos*M)*s)
theorem start_candidate_args(a:MachineState):
    let f:=run startCandidateArgs a
    f.indices 190451=0 ∧ f.indices 191411=blockOffset (a.indices 191420) (a.indices 191401) (a.indices 191410) (a.indices 190379) ∧
    ∀ q,q∉[190451,191414,191411] → f.indices q=a.indices q:=by
  intro f;refine ⟨?_,?_,?_⟩
  · simp [f,startCandidateArgs,run,applyAssignment,value,destination]
  · simp [f,startCandidateArgs,blockOffset,run,applyAssignment,value,destination,two_mul,Nat.add_assoc]
  · intro q kept;simp at kept;simp [f,startCandidateArgs,run,applyAssignment,value,destination,Function.update_apply,kept]

theorem open_candidate_block {n r k T h s M:ℕ} (side:Bool) (x:Fin k→ℂ) (c:Fin r→ℂ) (z:ℂ) (tgt:Fin n)
    (I:GridKey) (a:MachineState) (pc:a.pc=0) (radix:a.registers 190368=(2:ℝ)^h)
    (row:StoredCandidate x (if side then star z else z) T h I (a.indices 191400+4*a.indices 191401) a.memory)
    (trm:a.indices 190379=s) (maxRank:a.indices 191410=M) (rank:a.indices (savedLowRank side)=r)
    (dim:a.indices 180000=n) (atT:a.indices 190453=tgt.val)
    (poleRoom:a.indices 113707+2*n≤a.indices 191420) (cfRoom:a.indices (savedLowRank side+4)+2*(r*n)≤a.indices 191420)
    (node:NLAPolynomialDegree.readComplex a.memory (a.indices 113707) tgt.val=z)
    (coef:∀ i:Fin r,NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank side+4)) (i.val*n+tgt.val)=c i):
    let B:=blockOffset (a.indices 191420) (a.indices 191401) M s
    ∃ t f l u,execute openCandidateBlock t a=some f ∧ Halted openCandidateBlock f ∧ t≤48+11*Nat.clog 2 (k+1) ∧
      LocatedRange x h I l u ∧ f.indices 185241=l ∧ f.indices 190451=0 ∧ ActiveCandidateData side x c z tgt I T h s M B f ∧
      f.memory=a.memory ∧ (∀ q,candidateIxKept q → q∉[190451,191414,191411] → f.indices q=a.indices q) ∧
      ∀ q,candidateReKept q → f.registers q=a.registers q:=by
  intro B
  obtain ⟨t,b,lo,hi,go,hb,cost,r,lower,zero,enabled,bin,ctr,width,bm,bi,br⟩:=open_target_candidate x _ I a pc radix row
  let e:MachineState:={b with pc:=0}
  obtain ⟨prep,hf,_⟩:=program_correct startCandidateArgs e rfl
  let f:=relocateState openTargetCandidate.length (run startCandidateArgs e)
  obtain ⟨first,dst,ix⟩:=start_candidate_args e
  have fi(q:ℕ)(safe:candidateIxKept q)(other:q∉[190451,191414,191411]):f.indices q=a.indices q:=(ix _ other).trans (bi q safe)
  have fr(q:ℕ):f.registers q=b.registers q:=congrFun (run_reals startCandidateArgs e) q
  have fm:f.memory=a.memory:=(run_memory _ e).trans bm
  have id:f.indices 191411=B:=by
    rw [show f.indices 191411=blockOffset (b.indices 191420) (b.indices 191401) (b.indices 191410) (b.indices 190379) from dst,
      bi 191420 (by decide),bi 191401 (by decide),bi 191410 (by decide),bi 190379 (by decide),maxRank,trm]
  have bound:a.indices 191420≤B:=Nat.le_add_right _ _
  have flag:f.indices 191409=b.indices 191409:=ix 191409 (by decide)
  have poles:=fi 113707 (by decide) (by decide)
  have coeff:=fi (savedLowRank side+4) (by cases side <;> decide) (by cases side <;> decide)
  refine ⟨_,f,lo,hi,execute_sequence _ _ _ _ _ _ _ go hb prep,halted_sequence _ _ _ hf,by change t+1+5≤_;omega,r,(ix _ (by decide)).trans lower,first,?_,fm,fi,
    fun q keep=>(fr q).trans (br q keep)⟩
  refine ⟨id,(fi _ (by decide) (by decide)).trans maxRank,(fi _ (by decide) (by decide)).trans trm,
    (fi _ (by cases side <;> decide) (by cases side <;> decide)).trans rank,(ix _ (by decide)).trans zero,
    flag.symm ▸ bin,flag.symm ▸ enabled,(fi _ (by decide) (by decide)).trans atT,(fi _ (by decide) (by decide)).trans dim,
    by rw [poles];exact poleRoom.trans bound,by rw [coeff];exact cfRoom.trans bound,
    by rw [fm,poles];exact node,by rw [fm,coeff];exact coef,?_,(fr _).trans width⟩
  exact (show cellCenterAt f=cellCenterAt b from Complex.ext (fr _) (fr _)).trans ctr
end NLARootBatch.MomentGeometry
end
