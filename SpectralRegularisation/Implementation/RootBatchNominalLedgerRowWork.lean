module

public import SpectralRegularisation.Implementation.RootBatchNominalPackedNextCellWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.Log.Nominal
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentLoopCode
open NLARootBatch.MomentEmbed
def inner:=code 187706 187700 187707 packCell
abbrev innerKept (x:ℕ):Prop:=x≠187706 ∧ (x < 187721 ∨ 187728 < x)
theorem Ports.move {z:Layout}{a b:MachineState}(h:Ports z a)
    (keep:∀x,innerKept x → b.indices x=a.indices x):Ports z b:=by
  exact ⟨(keep _ (by decide)).trans h.dim,(keep _ (by decide)).trans h.count,(keep _ (by decide)).trans h.bank,
    (keep _ (by decide)).trans h.left,(keep _ (by decide)).trans h.right,(keep _ (by decide)).trans h.one,
    (keep _ (by decide)).trans h.stride,(keep _ (by decide)).trans h.u⟩
theorem pack_one_row {z:Layout}(src:ℕ→ℝ)(j:Fin z.k)(a:MachineState)(pc:a.pc=0)(ports:Ports z a)
    (row:a.indices 187705=j.val)(col:a.indices 187706=0)(old:Filled z src a.memory j.val 0):
    ∃ t f,execute inner t a=some f ∧ Halted inner f ∧ t≤30*z.n+1 ∧ Filled z src f.memory (j.val+1) 0 ∧
    (∀x,innerKept x → f.indices x=a.indices x) ∧ ∀x,(x < 187721 ∨ 187727 < x) → f.registers x=a.registers x:=by
  let I:=fun (i:ℕ)(b:MachineState)=>Filled z src b.memory j.val i ∧
    (∀x,innerKept x → b.indices x=a.indices x) ∧ ∀x,(x < 187721 ∨ 187727 < x) → b.registers x=a.registers x
  have init:I 0 a:=⟨old,fun _ _=>rfl,fun _ _=>rfl⟩
  have step(i:ℕ)(b:MachineState)(fit:i < z.n)(_pc:b.pc=0)(cursor:b.indices 187706=i)(count:b.indices 187700=z.n)
      (unit:b.indices 187707=1)(v:I i b):
      ∃ t f,execute packCell t {b with pc:=0}=some f ∧ Halted packCell f ∧ t≤28 ∧
        f.indices 187706=i ∧ f.indices 187700=z.n ∧ f.indices 187707=1 ∧
        I (i+1) (countedLoopBump (relocateState 1 f) 187706 187707 0):=by
    let c:MachineState:={b with pc:=0}
    have port:Ports z c:=ports.move v.2.1
    have rr:c.indices 187705=j.val:=(v.2.1 _ (by decide)).trans row
    obtain ⟨f,run,hf,mem,ix,re⟩:=packed_cell c rfl unit
    have cells:=next_words port j ⟨i,fit⟩ rr cursor v.1
    refine ⟨28,f,run,hf,le_rfl,(ix _ (by decide)).trans cursor,(ix _ (by decide)).trans count,(ix _ (by decide)).trans unit,?_,?_,?_⟩
    · change Filled z src f.memory j.val (i+1);rw [mem];exact cells
    · intro x hx
      change Function.update f.indices 187706 _ x=a.indices x
      rw [Function.update_of_ne hx.1];exact (ix _ hx.2).trans (v.2.1 _ hx)
    · intro x hx;exact (re _ hx).trans (v.2.2 _ hx)
  obtain ⟨t,f,go,hf,cost,done⟩:=counted_rows packCell 187706 187700 187707 z.n 28 (by decide) (by decide) I a
    pc col ports.dim ports.one init step (fun _ _ _ h=>h)
  exact ⟨t,f,go,hf,by simpa [Nat.mul_comm] using cost,before_wrap z done.1,done.2.1,done.2.2⟩
end NLARootBatch.Log.Nominal
end
