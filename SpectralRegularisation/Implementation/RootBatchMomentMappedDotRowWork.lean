module

public import SpectralRegularisation.Implementation.RootBatchMomentMappedDotCellWork
public import SpectralRegularisation.Implementation.RootBatchMomentNaturalReadWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLAPolynomialDegree
def mappedDotLabelSetup : List Assignment := [.add 185240 185350 185359]
def mappedDotPositionSetup : List Assignment := [.add 185240 185355 185241]
def mappedDotRow := sequenceProgram (program mappedDotLabelSetup)
  (sequenceProgram momentReadNatural (sequenceProgram (program mappedDotPositionSetup)
    (sequenceProgram momentReadNatural mappedDotCell)))

/-- Both indirections are performed by the checked real-to-natural decoder.
Only the fine support is traversed, regardless of the coarse neighborhood size. -/
theorem mapped_dot_row (a : MachineState) (pc : a.pc=0) (label pos : ℕ)
    (labelWord : a.memory (a.indices 185350+a.indices 185359)=(label:ℝ))
    (mapWord : a.memory (a.indices 185355+label)=(pos:ℝ))
    (apart : a.indices 185357+2≤a.indices 185358) :
    ∃ t f,execute mappedDotRow t a=some f ∧ Halted mappedDotRow f ∧
      t≤60+11*Nat.clog 2 (label+1)+11*Nat.clog 2 (pos+1) ∧
      readComplex f.memory (mappedDotLeftAddress a) 0=star (readComplex a.memory (mappedDotFeatureAddress a) 0) ∧
      readComplex f.memory (mappedDotRightAddress a) 0=readComplex a.memory (a.indices 185356+2*pos) 0 ∧
      (∀ x,x≠mappedDotLeftAddress a → x≠mappedDotLeftAddress a+1 →
        x≠mappedDotRightAddress a → x≠mappedDotRightAddress a+1 → f.memory x=a.memory x) ∧
      (∀ k,185350≤k → k<185360 ∨ 185373≤k → f.indices k=a.indices k) ∧
      (∀ k,185385≤k → f.registers k=a.registers k) := by
  obtain ⟨start,hs,_⟩ := program_correct mappedDotLabelSetup a pc
  let c := {run mappedDotLabelSetup a with pc:=0}
  have cm : c.memory=a.memory := run_memory _ _
  have cid (k : ℕ) (out : k≠185240) : c.indices k=a.indices k := by
    simp [c,mappedDotLabelSetup,run,applyAssignment,destination,value,out]
  have ca : c.indices 185240=a.indices 185350+a.indices 185359 := by
    simp [c,mappedDotLabelSetup,run,applyAssignment,destination,value]
  obtain ⟨u,b,read1,hb,t1,lab,bm,bix,bre⟩ := moment_read_natural c rfl label (by rw [cm,ca];exact labelWord)
  have bi (k : ℕ) (hk : 185350≤k) : b.indices k=a.indices k :=
    (bix k (by omega) (by omega) (by omega)).trans (cid k (by omega))
  let b0 := {b with pc:=0}
  obtain ⟨middle,hm,_⟩ := program_correct mappedDotPositionSetup b0 rfl
  let d := {run mappedDotPositionSetup b0 with pc:=0}
  have dm : d.memory=a.memory := (run_memory _ _).trans (bm.trans cm)
  have did (k : ℕ) (out : k≠185240) : d.indices k=b.indices k := by
    simp [d,b0,mappedDotPositionSetup,run,applyAssignment,destination,value,out]
  have da : d.indices 185240=a.indices 185355+label := by
    simp [d,b0,mappedDotPositionSetup,run,applyAssignment,destination,value,bi 185355 (by decide),lab]
  obtain ⟨v,e,read2,he,t2,position,em,eix,ere⟩ := moment_read_natural d rfl pos (by rw [dm,da];exact mapWord)
  let q := {e with pc:=0}
  have qi (k : ℕ) (hk : 185350≤k) : q.indices k=a.indices k :=
    (eix k (by omega) (by omega) (by omega)).trans ((did k (by omega)).trans (bi k hk))
  have qm : q.memory=a.memory := em.trans dm
  have qr (k : ℕ) (hk : 185385≤k) : q.registers k=a.registers k :=
    (ere k (by omega)).trans ((congrFun (run_reals mappedDotPositionSetup b0) k).trans
      ((bre k (by omega)).trans (congrFun (run_reals mappedDotLabelSetup a) k)))
  obtain ⟨g,copy,hg,left,right,mem,ix,re⟩ := mapped_dot_cell q rfl
    (by rw [qi 185357 (by decide),qi 185358 (by decide)];exact apart)
  let f := relocateState (program mappedDotLabelSetup).length
    (relocateState momentReadNatural.length (relocateState (program mappedDotPositionSetup).length
      (relocateState momentReadNatural.length g)))
  have fl : mappedDotLeftAddress q=mappedDotLeftAddress a := by
    simp only [mappedDotLeftAddress,qi 185357 (by decide),qi 185359 (by decide)]
  have fr : mappedDotRightAddress q=mappedDotRightAddress a := by
    simp only [mappedDotRightAddress,qi 185358 (by decide),qi 185359 (by decide)]
  have fu : mappedDotFeatureAddress q=mappedDotFeatureAddress a := by
    simp only [mappedDotFeatureAddress,qi 185352 (by decide),qi 185359 (by decide),
      qi 185353 (by decide),qi 185354 (by decide)]
  have fx : mappedDotProductAddress q=a.indices 185356+2*pos := by
    simp only [mappedDotProductAddress,qi 185356 (by decide),show q.indices 185241=pos from position]
  refine ⟨1+1+(u+1+(1+1+(v+1+26))),f,
    execute_sequence _ _ _ _ _ _ _ start hs (execute_sequence _ _ _ _ _ _ _ read1 hb
      (execute_sequence _ _ _ _ _ _ _ middle hm (execute_sequence _ _ _ _ _ _ _ read2 he copy))),
    halted_sequence _ _ _ (halted_sequence _ _ _ (halted_sequence _ _ _ (halted_sequence _ _ _ hg))),
    by omega,?_,?_,?_,?_,?_⟩
  · simpa only [f,relocateState,fl,fu,qm] using left
  · simpa only [f,relocateState,fr,fx,qm] using right
  · intro x hl hli hr hri
    exact (mem x (fl ▸ hl) (by simpa only [fl] using hli) (fr ▸ hr) (by simpa only [fr] using hri)).trans (congrFun qm x)
  · intro k hk outside
    exact (ix k outside).trans (qi k hk)
  · intro k hk
    exact (re k (Or.inr hk)).trans (qr k hk)
#print axioms mapped_dot_row
end NLARootBatch.MomentConstruction
end
