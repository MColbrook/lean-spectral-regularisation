module

public import SpectralRegularisation.Implementation.FastL1TreeInsertInternalWork
public import SpectralRegularisation.Implementation.FastL1TreeInsertLeafWork

@[expose] public section

/-! Full executed logarithmic descent. Remaining height is a proof
measure only; runtime uses the actual leaf-index guard and stored
boundaries. No height, path, rank or clock certificate is an input. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1TreeInsertLoop
open DeterministicSpectralRegularisation NLAFastL1Record NLAFastL1TreeShape NLAFastL1TreeMeaning
  NLAFastL1TreeParentLoopData NLAFastL1TreeInsertProgram NLAFastL1TreeInsertMetadata
  NLAFastL1TreeInsertInternal NLAFastL1TreeInsertLeaf

theorem node_in_tree (D d row : ℕ) (hd : d ≤ D) (hr : row<2^d) :
    nodeIndex d row<2*2^D-1 := by
  have hBound:=(node_bounds d row hr).2
  have hPow : 2^(d+1) ≤ 2^(D+1):=Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at hPow
  omega

theorem insert_suffix_correct (remaining D treeBase g d row : ℕ) (xs : List Record)
    (labels : ℕ → ℕ) (f : ℕ → ℝ) (active : Finset ℕ) (s : MachineState) (hScene : Scene xs labels)
    (hDepth : d+remaining=D) (hp : s.pc=5) (hMeta : Metadata D treeBase xs labels f g d row s)
    (hr : row<2^d) (hg : g∈leaves xs.length row remaining)
    (hProgress : Progress D xs.length treeBase labels f active (labels g) d s.memory) :
    ∃ ticks final,execute insertProgram ticks s=some final ∧ Halted insertProgram final ∧
      Boundaries (2^D) xs treeBase 0 final.memory ∧
      Full D xs.length treeBase labels f (insert (labels g) active) final.memory ∧
      (∀ a,a<treeBase ∨ treeBase+9*(2*2^D-1) ≤ a → final.memory a=s.memory a) ∧
      ticks ≤ 44*remaining+28 := by
  induction remaining generalizing d row s with
  | zero =>
    have hEq : d=D:=by omega
    subst d
    obtain ⟨t,final,he,hh,hMetaFinal,hFull,hFoot,ht⟩:=finish_leaf D treeBase g row xs labels f active s
      hScene hp hMeta hr hg hProgress
    have hTop:=node_in_tree D D row le_rfl hr
    refine ⟨t,final,he,hh,hMetaFinal.boundaries,hFull,?_,by omega⟩
    intro a ha
    exact hFoot a (by omega)
  | succ remaining ih =>
    have hd : d<D:=by omega
    have hG : g∈leaves xs.length row (D-d):=by
      have hH : D-d=remaining+1:=by omega
      rw [hH];exact hg
    obtain ⟨ti,child,c,hStep,hpc,hRow,hMetaC,hMember,hNext,hFoot,htI⟩:=
      internal_step D treeBase g d row xs labels f active s hScene hp hMeta hd hr hG hProgress
    have hNextDepth : d+1+remaining=D:=by omega
    have hMember' : g∈leaves xs.length child remaining:=by
      have hH : D-(d+1)=remaining:=by omega
      simpa only [hH] using hMember
    obtain ⟨tr,final,hRest,hHalt,hBoundaries,hFull,hOutside,htR⟩:=
      ih (d+1) child c hNextDepth hpc hMetaC hRow hMember' hNext
    have hTop:=node_in_tree D d row hd.le hr
    refine ⟨ti+tr,final,?_,hHalt,hBoundaries,hFull,?_,by omega⟩
    · rw [execute_add,hStep,Option.bind_some]
      exact hRest
    · intro a ha
      exact (hOutside a ha).trans (hFoot a (by omega))

end NLAFastL1TreeInsertLoop
end
