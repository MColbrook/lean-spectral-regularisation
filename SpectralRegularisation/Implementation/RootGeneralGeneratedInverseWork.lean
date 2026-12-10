module

public import SpectralRegularisation.Implementation.RootGeneralGeneratorExecutionWork
public import SpectralRegularisation.Implementation.RootGeneralInverseCallWork

@[expose] public section

/-! The generated factors drive the structured inverse of the very same
matrix read at the auxiliary pointer before the generators execute. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootGeneralAuxiliaryLayout
  NLARootGeneralAuxiliaryProduct NLAFFTClientCauchyDenseCanonicalData NLAStructuredCorrection
  NLAAuxiliaryCauchyNodes NLARootGeneralCandidate NLAFFTClientStoredCandidatePrefix
  NLAFFTClientStoredCandidateMatrixPrefix NLARootGeneralInverse NLAUniformMatrixScheduler

def generatedInverseProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  sequenceProgram (generatorProgram scheme) (inverseCall scheme)

def generatedInverseClock (q R : ℕ) (g : Layout) :=
  generatorClock q R g+1+(8+NLASourceYInverseProgram.clock q R g.n (g.r+2)
    g.auxiliary (leftOutput g) g.rightTop (outputEnd g))

theorem generated_inverse {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    {g : Layout} {l z : Fin g.n → ℂ} {Q : Matrix (Fin g.n) (Fin g.r) ℂ}
    {G : Matrix (Fin g.r) (Fin g.n) ℂ} (s : MachineState) (pc : s.pc=0)
    (book : Book g s) (hn : 1 ≤ g.n) (live : Live g) (w : Words g l z Q G s) (gu : Guards l z)
    (upper : rawMatrix s.memory g.cauchy g.n g.n=cauchyArray z (shiftedNodes 12))
    (middle : rawMatrix s.memory g.coordinates g.n g.n=coordinates l z Q G*cauchyArray z (shiftedNodes 12))
    (stored : rawMatrix s.memory g.auxiliary g.n g.n=
      cauchyArray (shiftedNodes 8) l*coordinates l z Q G*cauchyArray z (shiftedNodes 12))
    (unit : IsUnit (rawMatrix s.memory g.auxiliary g.n g.n)) :
    ∃ ticks f,execute (generatedInverseProgram scheme) ticks s=some f ∧ Halted (generatedInverseProgram scheme) f ∧
      ticks ≤ generatedInverseClock q R g ∧ PackBook g f ∧ Prefix g.auxiliary s f ∧
      (∀ i, 129000 ≤ i → f.indices i=s.indices i) ∧ (∀ i, 32 ≤ i → f.registers i=s.registers i) ∧
      rawMatrix f.memory g.auxiliary g.n g.n*rawMatrix s.memory g.auxiliary g.n g.n=1 ∧
      rawMatrix s.memory g.auxiliary g.n g.n*rawMatrix f.memory g.auxiliary g.n g.n=1 := by
  obtain ⟨u,b,eb,hb,cb,bk,pm,ib,rb,left,right⟩:=
    generators scheme hq s pc book hn live w gu upper middle
  let b0:={b with pc:=0}
  have keep : rawMatrix b0.memory g.auxiliary g.n g.n=rawMatrix s.memory g.auxiliary g.n g.n :=
    rawMatrix_prefix _ _ _ _ _ _ pm (by rfl)
  have exactT:=keep.trans stored
  have ub : IsUnit (rawMatrix b0.memory g.auxiliary g.n g.n) := keep.symm ▸ unit
  have disp:=auxiliary_displacement (shiftedNodes 8) (shiftedNodes 12) l z Q G
    (fun i j=>shiftedNodes_apart_of_norm_bound 8 2 (by norm_num) (by norm_num) _ (gu.referenceNorm j) i)
    gu.apart (fun i j=>(shiftedNodes_apart_of_norm_bound 12 3 (by norm_num) (by norm_num) _ (gu.queryNorm i) j).symm)
  have physical : diagonal (shiftedNodes 8)*rawMatrix b0.memory g.auxiliary g.n g.n-
      rawMatrix b0.memory g.auxiliary g.n g.n*diagonal (shiftedNodes 12)=
      rawMatrix b0.memory (leftOutput g) g.n (g.r+2)*rawMatrix b0.memory g.rightTop (g.r+2) g.n := by
    rw [exactT]
    exact disp.trans (congrArg₂ (·*·) left.symm right.symm)
  obtain ⟨v,d,ed,hd,cd,inv,rev,md,idg,rd⟩:=inverse_call scheme hq b0 rfl
    bk.order bk.width bk.auxiliary bk.leftOut bk.rightTop bk.endPtr' ub physical
  have trace:=execute_sequence (generatorProgram scheme) (inverseCall scheme) s b d u v eb hb ed
  have anchor : g.auxiliary ≤ outputEnd g := by
    dsimp [outputEnd,leftOutput,lastT,blockT,Layout.rightEnd,Layout.rightBottom,Layout.rightBlock,
      Layout.rightTop,Layout.leftBlock,Layout.leftSum,Layout.endPtr]
    omega
  refine ⟨_,_,trace,halted_sequence _ _ _ hd,?_,bk.transfer (fun i hi=>idg i (by omega)),?_,?_,?_,?_,?_⟩
  · unfold generatedInverseClock
    omega
  · intro x hx
    have idx : x < NLASourceGramLayout.base g.n (g.r+2) g.auxiliary (leftOutput g) g.rightTop (outputEnd g) := by
      dsimp [NLASourceGramLayout.base]
      omega
    have bdx : x < g.endPtr := by dsimp [Layout.endPtr];omega
    exact (md x idx (Or.inl (hx.trans_le anchor)) (Or.inl hx)).trans (pm x bdx)
  · intro i hi
    exact (idg i (by omega)).trans (ib i hi)
  · intro i hi
    exact (rd i (by omega)).trans (rb i hi)
  · exact keep ▸ inv
  · exact keep ▸ rev

end NLARootGeneralGenerator
end
