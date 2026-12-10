module

public import SpectralRegularisation.Implementation.RootBatchGatherContextWork
public import SpectralRegularisation.Implementation.RootBatchGatherChargeWork

@[expose] public section

/-! A successful scan step pays for the two copied rows. A skipped
label pays only the fixed guard, whether the panel is full or the label
is unflagged. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation NLALocalIterationMixedMomentLoopCode

def gatherLoop := code 130861 130850 130862 stepCode
def credit (a : MachineState) (j : ℕ) :=
  8*j+(12*a.indices 130874+33)*(chosenIds a j).length

theorem bump_progress {a b : MachineState} {j : ℕ} (h : Progress a j b) :
    Progress a j (countedLoopBump b 130861 130862 0) := by
  refine ⟨?_,?_,h.reals,h.left,h.right,h.memory⟩
  · simpa [countedLoopBump] using h.counter
  · intro i hi ne
    simpa only [countedLoopBump,Function.update_of_ne ne] using h.metadata i hi ne

theorem advance {a s : MachineState} {j : ℕ} (arena : Arena a) (cur : Progress a j s)
    (idx : s.indices 130861=j) (bound : j<a.indices 130850) :
    ∃ t f,execute stepCode t {s with pc:=0}=some f ∧ Halted stepCode f ∧
      credit a j+t+2≤credit a (j+1) ∧ f.indices 130861=j ∧ f.indices 130850=a.indices 130850 ∧
      f.indices 130862=1 ∧ Progress a (j+1) f := by
  have ctx:=row_context arena cur idx bound
  have nword : s.indices 130850=a.indices 130850:=cur.metadata 130850 (by unfold stable;decide) (by decide)
  by_cases yes : chosen s
  · obtain ⟨free,mk⟩:=ctx.flag.mp yes
    have next : chosenIds a (j+1)=chosenIds a j++[j]:=labels_yes (flagWord a) free mk
    obtain ⟨l,r,sep⟩:=row_space arena ctx free bound
    obtain ⟨t,f,ex,hh,cost,cnt,mem,frame⟩:=step_yes s yes ctx.one l r sep
    obtain ⟨left,right,memOutside⟩:=changed_prefix arena cur ctx bound free mem
    refine ⟨t,f,ex,hh,?_,(frame 130861 (by unfold stable;decide)).trans idx,
      (frame 130850 (by unfold stable;decide)).trans nword,(frame 130862 (by unfold stable;decide)).trans ctx.one,?_⟩
    · rw [ctx.stride] at cost
      unfold credit
      simp only [next,List.length_append,List.length_cons,List.length_nil,Nat.mul_add,Nat.mul_one]
      omega
    · refine ⟨?_,fun i hi hne=>(frame i hi).trans (cur.metadata i hi hne),
        (step_scalar_frame ex _ (by decide)).trans cur.reals,next ▸ left,next ▸ right,memOutside⟩
      rw [next,cnt,cur.counter];simp
  · have no : ¬((chosenIds a j).length<a.indices 130851 ∧ flagWord a j=true):=fun h=>yes (ctx.flag.mpr h)
    have next : chosenIds a (j+1)=chosenIds a j:=labels_no (flagWord a) no
    obtain ⟨t,f,ex,hh,cost,cnt,mem,frame⟩:=step_no s yes
    refine ⟨t,f,ex,hh,?_,(frame 130861 (by unfold stable;decide)).trans idx,
      (frame 130850 (by unfold stable;decide)).trans nword,(frame 130862 (by unfold stable;decide)).trans ctx.one,?_⟩
    · unfold credit;rw [next];omega
    · refine ⟨(cnt.trans cur.counter).trans (congrArg List.length next.symm),fun i hi hn=>(frame i hi).trans (cur.metadata i hi hn),
        (step_scalar_frame ex _ (by decide)).trans cur.reals,?_,?_,?_⟩
      · rw [mem,next];exact cur.left
      · rw [mem,next];exact cur.right
      · intro x h1 h2;rw [mem];exact cur.memory x h1 h2

theorem gather_loop (a : MachineState) (pc : a.pc=0) (empty : a.indices 130860=0)
    (start : a.indices 130861=0) (arena : Arena a) :
    ∃ t f,execute gatherLoop t a=some f ∧ Halted gatherLoop f ∧ Progress a (a.indices 130850) f ∧
      t≤8*a.indices 130850+(12*a.indices 130874+33)*(chosenIds a (a.indices 130850)).length+1 := by
  let N:=a.indices 130850
  have body (j : ℕ) (s : MachineState) (lt : j<N) (_ : s.pc=0) (ix : s.indices 130861=j)
      (_ : s.indices 130850=N) (_ : s.indices 130862=1) (p : Progress a j s) :
      ∃ t b,execute gatherLoop t {s with pc:=1}=some b ∧ credit a j+t+2≤credit a (j+1) ∧
        gatherLoop[b.pc]?=some (.indexAdd 130861 130861 130862 0) ∧ b.indices 130861=j ∧
        b.indices 130850=N ∧ b.indices 130862=1 ∧ Progress a (j+1) (countedLoopBump b 130861 130862 0) := by
    obtain ⟨t,f,ex,hh,c,co,nn,one,pr⟩:=advance arena p ix lt
    obtain ⟨e,h⟩:=kernel_execute 130861 130850 130862 stepCode {s with pc:=1} f rfl t ex hh
    exact ⟨t,_,e,c,h,co,nn,one,bump_progress (a:=a) (b:=relocateState 1 f) (j:=j+1) {pr with}⟩
  obtain ⟨t,f,ex,atStop,_,_,_,data,cost⟩:=counted_by_cost gatherLoop 130861 130850 130862 0 1
    (stepCode.length+1) N (credit a) (by decide) (by decide) (guard_at ..) (Progress a) body
    N 0 a (by omega) pc start rfl arena.one (initial_progress _ empty)
  refine ⟨t,f,ex,code_halted _ _ _ _ _ atStop,{data with},?_⟩
  simpa [credit,chosenIds,labels,N] using cost

end NLARootBatch.Gather
end
