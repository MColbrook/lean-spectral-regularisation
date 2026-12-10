module

public import SpectralRegularisation.Implementation.RootBatchReferenceEmitCandidateBlockWork
public import SpectralRegularisation.Implementation.RootBatchReferenceOpenCandidateBlockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def storedCandidateCoefficients(side:Bool):=sequenceProgram openCandidateBlock (emitCandidateBlock side)
def candidateBlockIKept(q:ℕ):Prop:=candidateIxKept q ∧ q∉[190451,191414,191411] ∧ targetColumnIKept q
def candidateBlockRKept(q:ℕ):Prop:=candidateReKept q ∧ maskReKept q
instance(q:ℕ):Decidable (candidateBlockIKept q):=inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance(q:ℕ):Decidable (candidateBlockRKept q):=inferInstanceAs (Decidable (_ ∧ _))

theorem stored_candidate_coefficients {n r k T h s M:ℕ} (side:Bool) (x:Fin k→ℂ) (c:Fin r→ℂ) (z:ℂ) (tgt:Fin n)
    (I:GridKey) (a:MachineState) (pc:a.pc=0) (radix:a.registers 190368=(2:ℝ)^h)
    (row:StoredCandidate x (if side then star z else z) T h I (a.indices 191400+4*a.indices 191401) a.memory)
    (trm:a.indices 190379=s) (maxRank:a.indices 191410=M) (rank:a.indices (savedLowRank side)=r)
    (dim:a.indices 180000=n) (atT:a.indices 190453=tgt.val)
    (poleRoom:a.indices 113707+2*n≤a.indices 191420) (cfRoom:a.indices (savedLowRank side+4)+2*(r*n)≤a.indices 191420)
    (node:NLAPolynomialDegree.readComplex a.memory (a.indices 113707) tgt.val=z)
    (coef:∀ i:Fin r,NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank side+4)) (i.val*n+tgt.val)=c i):
    let B:=blockOffset (a.indices 191420) (a.indices 191401) M s
    ∃ t f l u,execute (storedCandidateCoefficients side) t a=some f ∧ Halted (storedCandidateCoefficients side) f ∧
      t≤M*(14*s+67)+50+11*Nat.clog 2 (k+1) ∧ LocatedRange x h I l u ∧ f.indices 185241=l ∧
      (f.indices 191409=1 ↔ I∈acceptedKeys x (if side then star z else z) T h) ∧
      (∀ i,i<M → ∀ e,e<s → NLAPolynomialDegree.readComplex f.memory (B+2*(i*s)) e=paddedCoefficient x c (if side then star z else z) T h I i e) ∧
      (∀ y,y<B ∨ B+2*(M*s)≤y → f.memory y=a.memory y) ∧
      (∀ q,candidateBlockIKept q → f.indices q=a.indices q) ∧ ∀ q,candidateBlockRKept q → f.registers q=a.registers q:=by
  intro B
  obtain ⟨u,b,lo,hi,prep,hb,up,window,lower,zero,data,mem,bi,br⟩:=open_candidate_block side x c z tgt I a pc radix row
    trm maxRank rank dim atT poleRoom cfRoom node coef
  obtain ⟨v,f,run,hf,cost,written,frame,ix,regs⟩:=emit_candidate_block side x c z tgt I b data zero
  have saved:f.indices 191409=b.indices 191409:=ix 191409 (by decide)
  exact ⟨_,_,lo,hi,execute_sequence _ _ _ _ _ _ _ prep hb run,halted_sequence _ _ _ hf,by omega,window,
    (ix 185241 (by decide)).trans lower,saved.symm ▸ data.enabled,written,
    fun y out=>(frame y out).trans (congrFun mem y),
    fun q safe=>(ix q safe.2.2).trans (bi q safe.1 safe.2.1),fun q safe=>(regs q safe.2).trans (br q safe.1)⟩
end NLARootBatch.MomentGeometry
end
