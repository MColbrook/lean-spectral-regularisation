module

public import SpectralRegularisation.Implementation.RootBatchNominalLedgerRowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.Log.Nominal
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLALocalIterationMixedMomentLoopCode NLARootBatch.MomentEmbed
def resetColumn : List Assignment:=[.literal 187706 0]
def recordRow:=sequenceProgram (program resetColumn) inner
def allRows:=code 187705 187701 187707 recordRow
abbrev outerKept (i:ℕ):Prop:=i≠187705 ∧ innerKept i
theorem Ports.outerMove {z:Layout}{a b:MachineState}(h:Ports z a)
    (keep:∀x,outerKept x → b.indices x=a.indices x):Ports z b:=by
  exact ⟨(keep _ (by decide)).trans h.dim,(keep _ (by decide)).trans h.count,(keep _ (by decide)).trans h.bank,
    (keep _ (by decide)).trans h.left,(keep _ (by decide)).trans h.right,(keep _ (by decide)).trans h.one,
    (keep _ (by decide)).trans h.stride,(keep _ (by decide)).trans h.u⟩
theorem begin_record_row {z:Layout}(src:ℕ→ℝ)(j:Fin z.k)(a:MachineState)(pc:a.pc=0)(p:Ports z a)
    (row:a.indices 187705=j.val)(init:Filled z src a.memory j.val 0):
    ∃ t f,execute recordRow t a=some f ∧ Halted recordRow f ∧ t≤30*z.n+3 ∧ Filled z src f.memory (j.val+1) 0 ∧
    (∀i,innerKept i → f.indices i=a.indices i) ∧ ∀i,(i < 187721 ∨ 187727 < i) → f.registers i=a.registers i:=by
  let c:MachineState:={run resetColumn a with pc:=0}
  have keep(i:ℕ)(hi:innerKept i):c.indices i=a.indices i:=by simp [c,resetColumn,run,applyAssignment,destination,value,Function.update_of_ne hi.1]
  have pc0:c.indices 187706=0:=by simp [c,resetColumn,run,applyAssignment,destination,value]
  have cm:c.memory=a.memory:=run_memory _ _
  obtain ⟨t,f,go,hf,ct,done,ix,re⟩:=pack_one_row src j c rfl (p.move keep) ((keep _ (by decide)).trans row) pc0 (cm.symm ▸ init)
  have start:=program_correct resetColumn a pc
  refine ⟨_,_,execute_sequence _ _ _ _ _ 1 _ start.1 start.2.1 go,halted_sequence _ _ _ hf,by omega,done,?_,?_⟩
  · intro i hi;exact (ix _ hi).trans (keep _ hi)
  · intro i hi;exact (re _ hi).trans (congrFun (run_reals resetColumn a) i)
theorem pack_all_rows (z:Layout)(a:MachineState)(pc:a.pc=0)(ports:Ports z a)(zero:a.indices 187705=0):
    ∃ t f,execute allRows t a=some f ∧ Halted allRows f ∧ t≤z.k*(30*z.n+5)+1 ∧ Filled z a.memory f.memory z.k 0 ∧
    (∀x,outerKept x → f.indices x=a.indices x) ∧ ∀x,(x < 187721 ∨ 187727 < x) → f.registers x=a.registers x:=by
  let I:=fun (j:ℕ)(b:MachineState)=>Filled z a.memory b.memory j 0 ∧
    (∀x,outerKept x → b.indices x=a.indices x) ∧ ∀x,(x < 187721 ∨ 187727 < x) → b.registers x=a.registers x
  have init:I 0 a:=⟨⟨by intro r i b;unfold Before at b;omega,fun _ _=>rfl⟩,fun _ _=>rfl,fun _ _=>rfl⟩
  have step(j:ℕ)(b:MachineState)(fit:j < z.k)(_pc:b.pc=0)(cursor:b.indices 187705=j)(size:b.indices 187701=z.k)
      (one:b.indices 187707=1)(v:I j b):
      ∃ t f,execute recordRow t {b with pc:=0}=some f ∧ Halted recordRow f ∧ t≤30*z.n+3 ∧
        f.indices 187705=j ∧ f.indices 187701=z.k ∧ f.indices 187707=1 ∧ I (j+1) (countedLoopBump (relocateState 1 f) 187705 187707 0):=by
    let c:MachineState:={b with pc:=0}
    have port:Ports z c:=ports.outerMove v.2.1
    obtain ⟨t,f,go,hf,ct,done,ix,re⟩:=begin_record_row a.memory ⟨j,fit⟩ c rfl port cursor v.1
    refine ⟨t,f,go,hf,ct,(ix _ (by decide)).trans cursor,(ix _ (by decide)).trans size,(ix _ (by decide)).trans one,done,?_,?_⟩
    · intro x hx;change Function.update f.indices 187705 _ x=a.indices x
      rw [Function.update_of_ne hx.1];exact (ix _ hx.2).trans (v.2.1 _ hx)
    · intro x hx;exact (re _ hx).trans (v.2.2 _ hx)
  obtain ⟨t,f,run,hf,cost,v⟩:=counted_rows recordRow 187705 187701 187707 z.k (30*z.n+3) (by decide) (by decide) I a pc zero ports.count ports.one init step (fun _ _ _ h=>h)
  exact ⟨t,f,run,hf,by simpa [Nat.add_assoc] using cost,v⟩
end NLARootBatch.Log.Nominal
end
