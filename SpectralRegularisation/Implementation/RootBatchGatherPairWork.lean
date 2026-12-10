module

public import SpectralRegularisation.Implementation.RootBatchGatherLayoutWork
public import SpectralRegularisation.Implementation.RootBatchCopyMeaningWork

@[expose] public section

/-! Select one current label by its natural index. Copy the two already
contiguous source rows into position k of the two new sign panels. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def bindRow : List Assignment := [
  .mul 130880 130874 130861,.mul 130881 130874 130860,
  .add 130882 130852 130880,.add 130883 130853 130880,
  .add 130884 130857 130881,.add 130885 130858 130881]

def lp : Copy.Ports:=⟨130874,130882,130884,by decide,by decide,by decide⟩
def rp : Copy.Ports:=⟨130874,130883,130885,by decide,by decide,by decide⟩
def pairCode := sequenceProgram (program bindRow) (Copy.code [lp,rp])

def destL (a : MachineState) := a.indices 130857+a.indices 130874*a.indices 130860
def destR (a : MachineState) := a.indices 130858+a.indices 130874*a.indices 130860
def srcL (a : MachineState) := a.indices 130852+a.indices 130874*a.indices 130861
def srcR (a : MachineState) := a.indices 130853+a.indices 130874*a.indices 130861

structure RowViews (a b : MachineState) : Prop where
  length : b.indices 130874=a.indices 130874
  leftSource : b.indices 130882=srcL a
  rightSource : b.indices 130883=srcR a
  leftDest : b.indices 130884=destL a
  rightDest : b.indices 130885=destR a
  index : ∀ i,(i<130880 ∨ 130886 ≤ i)→ b.indices i=a.indices i
  memory : b.memory=a.memory

theorem bind_correct (a : MachineState) (pc : a.pc=0) :
    execute (program bindRow) 6 a=some (run bindRow a) ∧ Halted (program bindRow) (run bindRow a) ∧
    RowViews a (run bindRow a) := by
  obtain ⟨e,h,_⟩:=NLANaturalIndexCode.program_correct bindRow a pc
  refine ⟨e,h,?_,?_,?_,?_,?_,?_,run_memory _ _⟩
  all_goals try (solve | simp [bindRow,run,applyAssignment,value,destination,srcL,srcR,destL,destR])
  intro i hi
  apply run_index_outside
  intro x hx
  simp only [bindRow,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega

structure Pair (a f : MachineState) : Prop where
  left : ∀ j,j<a.indices 130874→ f.memory (destL a+j)=a.memory (srcL a+j)
  right : ∀ j,j<a.indices 130874→ f.memory (destR a+j)=a.memory (srcR a+j)
  memory : ∀ x,Copy.outside x (destL a) (a.indices 130874)→Copy.outside x (destR a) (a.indices 130874)→f.memory x=a.memory x
  indices : ∀ i,130800 ≤ i→(i<130880 ∨ 130886 ≤ i)→f.indices i=a.indices i

theorem pair_correct (a : MachineState) (pc : a.pc=0)
    (lclear : srcL a+a.indices 130874 ≤ destL a)
    (rclear : srcR a+a.indices 130874 ≤ destL a)
    (separated : destL a+a.indices 130874 ≤ destR a) :
    ∃ t f,execute pairCode t a=some f ∧ Halted pairCode f ∧ t≤12*a.indices 130874+31 ∧ Pair a f := by
  let b:=run bindRow a
  obtain ⟨eb,hb,view⟩:=bind_correct a pc
  change RowViews a b at view
  have sep (p : Copy.Ports) (hm : p∈[lp,rp]) : Copy.disjoint b p:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl <;> unfold Copy.disjoint <;>
      simp only [lp,rp,view.length,view.leftSource,view.rightSource,view.leftDest,view.rightDest] <;> omega
  obtain ⟨u,c,ec,hc,uc,frame,mem⟩:=Copy.copies_exec [lp,rp] b {b with pc:=0} rfl (fun _ _=>rfl) sep
  change c.memory=Copy.images b [lp,rp] b.memory at mem
  have ex:=execute_sequence (program bindRow) (Copy.code [lp,rp]) a b c 6 u eb hb ec
  refine ⟨_,_,ex,halted_sequence _ _ _ hc,?_,?_,?_,?_,?_⟩
  · change u≤6*b.indices 130874+12+(6*b.indices 130874+12+0) at uc;rw [view.length] at uc;omega
  · intro j hj
    have w:=Copy.images_field b [] [rp] lp b.memory j (by simpa only [lp,view.length] using hj)
      (by simp) (by
        intro q hq
        have eq : q=rp:=by simpa using hq
        subst q
        simp only [lp,rp,view.leftDest,view.rightDest,view.length,Copy.outside];omega)
    change c.memory (destL a+j)=_
    simpa only [mem,view.memory,lp,view.leftDest,view.leftSource,List.nil_append] using w
  · intro j hj
    have w:=Copy.images_field b [lp] [] rp b.memory j (by simpa only [rp,view.length] using hj)
      (by
        intro q hq
        have eq : q=lp:=by simpa using hq
        subst q
        simp only [lp,rp,view.rightSource,view.leftDest,view.length,Copy.outside];omega) (by simp)
    change c.memory (destR a+j)=_
    simpa only [mem,view.memory,rp,view.rightDest,view.rightSource,List.singleton_append,List.nil_append] using w
  · intro x ol orr
    change c.memory x=a.memory x
    rw [mem,Copy.images_outside,view.memory]
    intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl
    · simpa only [lp,view.length,view.leftDest] using ol
    · simpa only [rp,view.length,view.rightDest] using orr
  · intro i hi outside
    exact (frame i hi).trans (view.index i outside)

end NLARootBatch.Gather
end
