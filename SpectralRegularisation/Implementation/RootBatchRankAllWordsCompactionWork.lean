module

public import SpectralRegularisation.Implementation.RootBatchCompactRankExistentialInitWork
public import SpectralRegularisation.Implementation.RootBatchCompactRankPortSizesWork
public import SpectralRegularisation.Implementation.RootBatchRankLayoutInitializeWork
public import SpectralRegularisation.Implementation.RootBatchRankLayoutMoveWork
public import SpectralRegularisation.Implementation.RootBatchRankLayoutPublishWork
public import SpectralRegularisation.Implementation.RootBatchRankLayoutLengthsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.RankStorage
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def compactRank := sequenceProgram (program initArgs) (sequenceProgram moveGathered (program publishArgs))

structure CompactRecord (n r l : ℕ) (s f : MachineState) : Prop where
  frontier : f.indices 31=s.indices 113707+2*n+compactWords n r l
  live : ∀ x∈compactFields, f.indices x.1 + numericWidth n r l x.2 ≤ f.indices 31
  words : ∀ x∈compactFields, ∀ j, j<numericWidth n r l x.2 → f.memory (f.indices x.1+j)=s.memory (s.indices x.1+j)
  before : ∀ j,j<s.indices 113707+2*n → f.memory j=s.memory j
  ports : ∀ i : ℕ, 20 ≤ i → i ≠ 31 → i∉scratchPorts → i∉compactFields.map Prod.fst → f.indices i=s.indices i
  reals : ∀ i : ℕ, 9 ≤ i → f.registers i=s.registers i


private theorem finish_compact {n r l : ℕ} (s b : MachineState)(ready : b.pc=0)
    (sz : Sizes b.indices n r l)(dst : b.indices 194070=s.indices 113707+2*n)
    (total : b.indices 194071=compactWords n r l)(tmp : b.indices 194072=s.indices 31+compactWords n r l)
    (curs : b.indices 194074=b.indices 194072)(mem0 : b.memory=s.memory)(re0 : b.registers=s.registers)
    (ix : ∀ i : ℕ, 20 ≤ i → i∉scratchPorts → b.indices i=s.indices i)
    (query : s.indices 113707+2*n ≤ s.indices 31)
    (old : ∀ x∈compactFields, s.indices x.1+numericWidth n r l x.2 ≤ s.indices 31) :
    ∃ t f, execute (sequenceProgram moveGathered (program publishArgs)) t b=some f ∧ Halted (sequenceProgram moveGathered (program publishArgs)) f ∧
      t ≤ 12*compactWords n r l+150 ∧ CompactRecord n r l s f := by
  have widths:=sz.fieldWidth
  have sources (x : Field)(hx : x∈compactFields) : b.indices x.1=s.indices x.1 :=
    ix _ (compact_field_ports x hx).1 (compact_field_ports x hx).2.2.2
  have newTop : b.indices 31=s.indices 31 := ix _ (by decide) (by decide)
  have bd : b.indices 194070=s.indices 113707+2*n := dst
  have tc : b.indices 194071=compactWords n r l := total
  have sizes : gatherSize b.indices compactFields=compactWords n r l := sz.total
  obtain ⟨u,c,stepC,hC,cu,wm,before,ic,rc⟩:=move_gathered b ready
    (by intro x hx;rw [sources x hx,widths x hx,newTop];exact old x hx)
    (by rw [bd,newTop];exact query) (tc.trans sizes.symm)
    (by rw [newTop,tc];exact tmp) curs
  let d : MachineState:={c with pc:=0}
  let f:=run publishArgs d
  obtain ⟨stepF,hF,mf,rf,fin,pub,ip⟩:=publish_layout d rfl
  have afterWords (x : Field)(hx : x∈compactFields) : d.indices x.2=b.indices x.2 :=
    ic _ (compact_field_ports x hx).2.1 (compact_field_ports x hx).2.2.1
  have out : d.indices 194070=b.indices 194070 := ic _ (by decide) (by decide)
  have finalTop : f.indices 31=s.indices 113707+2*n+compactWords n r l:=by
    rw [fin,out,bd,gather_size_congr compactFields afterWords,sizes]
  have pos (x : Field)(hx : x∈compactFields) : f.indices x.1=b.indices 194070+publishedOffset b.indices x.1 compactFields:=by
    rw [pub x hx,out,published_offset_congr x.1 compactFields afterWords]
  have done:=execute_sequence _ _ _ _ _ _ _ stepC hC stepF
  refine ⟨_,_,done,halted_sequence _ _ _ hF,?_,?_⟩
  · change u+1+11≤_
    rw [tc] at cu;omega
  · change CompactRecord n r l s (relocateState _ f)
    refine ⟨finalTop,?_,?_,?_,?_,?_⟩
    · intro x hx;change f.indices x.1+_≤f.indices 31
      rw [pos x hx,finalTop,←widths x hx,bd,←sizes]
      have cap:=offset_and_width (p:=b.indices) (by decide +kernel : (compactFields.map Prod.fst).Nodup) hx
      omega
    · intro x hx j hj;change f.memory (f.indices x.1+j)=_
      rw [mf,pos x hx]
      have equal:=wm x hx j (by rwa [widths x hx])
      rw [sources x hx] at equal
      exact equal.trans (congrFun mem0 _)
    · intro j hj;change f.memory j=_
      rw [mf];exact (before j (by rwa [bd])).trans (congrFun mem0 _)
    · intro i hi nf unused free;change f.indices i=_
      have diff : i ≠ 194074 := by intro e;subst i;exact unused (by decide)
      exact (ip i hi nf free).trans ((ic _ hi diff).trans (ix _ hi unused))
    · intro i hi;change f.registers i=_
      exact (congrFun rf i).trans ((rc i hi).trans (congrFun re0 i))
theorem compact_rank {n r l : ℕ} (s : MachineState)(pc : s.pc=0)(n0 : s.indices 180000=n)
    (r0 : s.indices 181210=r)(l0 : s.indices 181211=l)
    (query : s.indices 113707+2*n ≤ s.indices 31)
    (old : ∀ x∈compactFields, s.indices x.1+numericWidth n r l x.2 ≤ s.indices 31) :
    ∃ t f, execute compactRank t s=some f ∧ Halted compactRank f ∧
      t ≤ 12*compactWords n r l+168 ∧ CompactRecord n r l s f := by

  obtain ⟨a,stepA,stopA,ma,ra,sz,dst,total,tmp,curs,ix⟩:=initial_layout_exists s pc n0 r0 l0
  let b : MachineState:={a with pc:=0}
  obtain ⟨v,f,rest,hf,bill,rec⟩:=finish_compact (n:=n) (r:=r) (l:=l) s b rfl sz dst total tmp curs ma ra ix query old
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ stepA stopA rest,halted_sequence _ _ _ hf,?_,?_⟩
  · change 17+1+v≤_;omega
  · exact ⟨rec.frontier,rec.live,rec.words,rec.before,rec.ports,rec.reals⟩
end NLARootBatch.RankStorage
end
