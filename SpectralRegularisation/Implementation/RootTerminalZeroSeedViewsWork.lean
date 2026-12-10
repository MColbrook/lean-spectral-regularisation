module

public import SpectralRegularisation.Implementation.RootTerminalSeedZeroWork
public import SpectralRegularisation.Implementation.RootTerminalRawCompactWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000
namespace NLARootTerminalCompact
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootLiteralFirstSelection NLARootReferenceContinuation NLAFFTClientCauchyDenseCanonicalData
  NLABalancedRecoveryStageSequence NLARootTerminalContinuation
open scoped Matrix.Norms.L2Operator

structure SeedViews (n : ℕ) (s f : MachineState) : Prop where
  current : physicalB n f=matrix n s 120001
  proxy : physicalE n f=0
  right : physicalX n f=matrix n s 120002
  inverse : physicalW n f=matrix n s 120003
  nodes : physicalValues n f=NLARootLiteralFirstSelection.nodes n s

theorem zeroed_seed_views {p : Parameters} {s f : MachineState} {A : CMatrix p.n} {δ : ℝ} {programSeed : Program}
    (h : Result p.n A δ programSeed p s) (z : Zeroed p.n s f) : StoredSpans p.n f.indices ∧ SeedViews p.n s f := by
  have up : s.indices 31≤f.indices 31:=by rw [z.front];omega
  have b:=z.indices 120001 (by decide) (by decide)
  have x:=z.indices 120002 (by decide) (by decide)
  have w:=z.indices 120003 (by decide) (by decide)
  have l:=z.indices 120004 (by decide) (by decide)
  have kept (idx : ℕ) (id : f.indices idx=s.indices idx) (bound : s.indices idx+2*(p.n*p.n)≤s.indices 31) :
      rawMatrix f.memory (f.indices idx) p.n p.n=matrix p.n s idx:=by
    rw [NLARootInitialCandidateFrames.raw_square,id]
    exact NLASeedEigenvectorDirectMeaning.matrix_prefix p.n _ _ _ _ bound z.memory_before
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨kept _ b h.reference.b_span,?_,kept _ x h.reference.x_span,kept _ w h.reference.w_span,?_⟩⟩
  · rw [b];simpa only [Nat.mul_assoc] using h.reference.b_span.trans up
  · rw [x];simpa only [Nat.mul_assoc] using h.reference.x_span.trans up
  · rw [w];simpa only [Nat.mul_assoc] using h.reference.w_span.trans up
  · rw [l];exact h.reference.nodes_span.trans up
  · rw [z.proxy,z.front];rfl
  · unfold physicalE
    rw [z.proxy,NLARootInitialCandidateFrames.raw_square]
    apply NLARootFirstIndividualPenalty.zero_matrix_of_words
    simpa only [squareWords,Nat.mul_assoc] using z.zero
  · funext i
    change NLAPolynomialDegree.readComplex f.memory (f.indices 120004) i.val=NLAPolynomialDegree.readComplex s.memory (s.indices 120004) i.val
    rw [l]
    apply Complex.ext
    · exact z.memory_before _ (by have:=i.isLt;have:=h.reference.nodes_span;omega)
    · exact z.memory_before _ (by have:=i.isLt;have:=h.reference.nodes_span;omega)

def compactSeed := sequenceProgram seedZero compact

theorem compact_seed {p : Parameters} {s : MachineState} {A : CMatrix p.n} {δ : ℝ} {programSeed : Program}
    (h : Result p.n A δ programSeed p s) (ctrl : LoopControls p s) :
    ∃ (t : ℕ) (f : MachineState),execute compactSeed t {s with pc:=0}=some f ∧ Halted compactSeed f ∧
      t≤4*squareWords p.n+12*compactEnd p.n+112 ∧ Layout p.n f ∧ SeedViews p.n s f ∧ LoopControls p f := by
  obtain ⟨t,a,ea,ha,ca,z,c⟩:=seed_zero h.reference.dimension ctrl
  obtain ⟨sp,v⟩:=zeroed_seed_views h z
  obtain ⟨u,b,eb,hb,cb,lay,words,bc⟩:=compact_raw z.dimension sp c
  obtain ⟨bb,ee,xx,ww,vv⟩:=compact_views lay words
  let out:=relocateState seedZero.length b
  have ex:=execute_sequence _ _ _ _ _ _ _ ea ha eb
  have halt:=halted_sequence seedZero compact b hb
  refine ⟨_,out,ex,halt,by omega,?_,?_,bc.delta,bc.radius,bc.level⟩
  · exact ⟨lay.dimension,lay.proxy,lay.right,lay.inverse,lay.nodes,lay.current,lay.front⟩
  · exact ⟨bb.trans v.current,ee.trans v.proxy,xx.trans v.right,ww.trans v.inverse,vv.trans v.nodes⟩
#print axioms zeroed_seed_views
#print axioms compact_seed
end NLARootTerminalCompact
end
