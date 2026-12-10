module

public import SpectralRegularisation.Implementation.RootBatchReferencePublishTargetRecordWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

structure OrdinalBank (n:ℕ) (a:MachineState):Prop where
  bound:a.indices 190544+(n+1)≤a.indices 31
  words:∀ i,i≤n → a.memory (a.indices 190544+i)=(i:ℝ)
def writeOffsetRecord (K:ℕ) (o:Offset K):Program:=sequenceProgram (inspectTargetOffset K o)
  (sequenceProgram (setOffset K o) publishTargetRecord)
def recordKept (k:ℕ):Prop:=completedProbeIndex k ∧ k≠31 ∧ (k<190550 ∨ 190557<k)
def recordRealKept (k:ℕ):Prop:=completedProbeReal k ∧ k∉[190556,190557,190440,190441]
instance (k:ℕ):Decidable (recordKept k):=by unfold recordKept;infer_instance
instance (k:ℕ):Decidable (recordRealKept k):=by unfold recordRealKept;infer_instance

theorem write_offset_record {n T h:ℕ} (x:Fin n→ℂ) (z:ℂ) (K start:ℕ) (I:GridKey) (o:Offset K)
    (a:MachineState) (pc:a.pc=0) (rad:∀ i,‖x i‖≤2) (ready:WindowReady x h start I a) (table:OrdinalBank n a)
    (depth:a.indices 190302=T) (fit:h≤T) (paths:∀ i,PathWords x T (a.indices 190340) a.memory i) (point:pointAt a=z):
    let J:=offsetCell K I o
    ∃ u f l w bit,execute (writeOffsetRecord K o) u a=some f ∧ Halted (writeOffsetRecord K o) f ∧
      u≤27*Nat.clog 2 (n+1)+201 ∧ f.indices 31=a.indices 31+4 ∧ LocatedRange x h J l w ∧
      (bit=1 ↔ J∈acceptedKeys x z T h) ∧ (bit=0 ∨ bit=1) ∧ TargetRecord J l bit (a.indices 31) f.memory ∧
      WindowReady x h start I f ∧ OrdinalBank n f ∧
      (∀ y,y<a.indices 31 ∨ a.indices 31+4≤y → f.memory y=a.memory y) ∧
      (∀ k,recordKept k → f.indices k=a.indices k) ∧ ∀ k,recordRealKept k → f.registers k=a.registers k:=by
  intro J
  obtain ⟨u,b,ch,hb,up,flag,bin,range,bm,ok,bi,br⟩:=inspect_target_offset x z K start I o a pc rad ready depth fit paths point
  let e:={b with pc:=0}
  obtain ⟨g,offset,hg,xx,yy,gi,gm,gr⟩:=set_offset K o I e rfl ok.cx ok.cy
  let s:={g with pc:=0}
  let l:=b.indices 190436
  let bit:=b.indices 190535
  have sm:s.memory=a.memory:=gm.trans bm
  have src:s.indices 190544=a.indices 190544:=(congrFun gi _).trans (bi 190544 (by decide))
  have base:s.indices 31=a.indices 31:=(congrFun gi _).trans (bi 31 (by decide))
  have lb:l≤n:=range.ordered.trans range.cap
  have bb:bit≤n:=by
    rcases bin with no|yes
    · change b.indices 190535≤n;rw [no];omega
    · obtain ⟨i,_,_⟩:=Finset.mem_image.mp (flag.mp yes)
      have ni:0<n:=lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
      change b.indices 190535≤n;rw [yes];omega
  obtain ⟨f,put,hf,top,record,free,fi,fr⟩:=publish_target_record s rfl J l bit (congrFun gi _) (congrFun gi _)
    (by rw [sm,src];exact table.words l lb) (by rw [sm,src];exact table.words bit bb) xx yy
  rw [base] at top record free
  have ix'(k:ℕ)(q:recordKept k):f.indices k=a.indices k:=(fi k q.2.1 q.2.2).trans ((congrFun gi k).trans (bi k q.1))
  have rx'(k:ℕ)(q:recordRealKept k):f.registers k=a.registers k:=by
    obtain ⟨old,more⟩:=q;simp at more
    exact (fr k (by tauto) (by tauto)).trans ((gr k (by tauto) (by tauto)).trans (br k old))
  have outside(y:ℕ)(out:y<a.indices 31 ∨ a.indices 31+4≤y):f.memory y=a.memory y:=(free y out).trans (congrFun sm y)
  have ready':WindowReady x h start I f:=by
    refine ⟨(ix' 190490 (by decide)).trans ready.dimension,(ix' 190345 (by decide)).trans ready.level,
      (ix' 190492 (by decide)).trans ready.stride,(ix' 190491 (by decide)).trans ready.startAddr,
      (ix' 190425 (by decide)).trans ready.depth,(ix' 190365 (by decide)).trans ready.leaves,?_,
      (rx' 190495 (by decide)).trans ready.cx,(rx' 190496 (by decide)).trans ready.cy,?_,?_⟩
    · exact (fr 190368 (by decide) (by decide)).trans ((gr 190368 (by decide) (by decide)).trans ok.radix)
    · exact ready.room.trans (by rw [top];omega)
    · apply ready.stored.transport;intro k lo hi;exact outside k (Or.inl (lt_of_lt_of_le hi ready.room))
  have tab':OrdinalBank n f:=by
    have same:=ix' 190544 (by decide)
    refine ⟨by rw [same,top];have:=table.bound;omega,?_⟩
    intro i small;rw [same,outside _ (Or.inl (by have:=table.bound;omega))];exact table.words i small
  refine ⟨_,_,l,b.indices 190360,bit,execute_sequence _ _ _ _ _ _ _ ch hb (execute_sequence _ _ _ _ _ _ _ offset hg put),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,top,range,flag,bin,record,
    (ready'.relocated _).relocated _,⟨tab'.bound,tab'.words⟩,outside,ix',rx'⟩
  change u+1+(4+1+16)≤_;omega
end NLARootBatch.MomentGeometry
end
