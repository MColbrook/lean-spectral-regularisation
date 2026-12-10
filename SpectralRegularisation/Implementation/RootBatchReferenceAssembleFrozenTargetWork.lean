module

public import SpectralRegularisation.Implementation.RootBatchReferenceObservedNormalizedRunWork
public import SpectralRegularisation.Implementation.RootBatchReferenceActualRunPartitionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups

/-- Choosing the already constructed finite run records gives one directory
and the same source-to-triangular-column permutation for the entire target. -/
theorem assemble_target_runs {n : ℕ} (lev : Fin n→ℕ) (ord : Antitone lev) (a : MachineState)
    (left : Bool) (R : CMatrix n) (y : Fin n→ℂ)
    (upper : ∀ i j:Fin n,j.val < i.val → R i j=0)
    (sum:a.indices 132797+2*n≤a.indices 133011)
    (directory:a.indices 133001+21*groupCount lev≤a.indices 132797)
    (runs : ∀ g:Fin (groupCount lev),Nonempty (TargetRun lev g a left R y)) :
    ∃ (gs : ℕ→SelectedGroup) (fields : ℕ→ℕ→ℕ),
      FrozenTargetGroups a n (groupCount lev) left gs fields ∧
      Nonempty (GroupPartition a left n (groupCount lev) gs fields R y) ∧
      ∀ g:Fin (groupCount lev),(gs g.val).size=groupSize lev g ∧ (gs g.val).height=height lev g :=by
  classical
  let w:=fun g:Fin (groupCount lev)=>(runs g).some
  let gs:=fun j:ℕ=>if h:j<groupCount lev then (w ⟨j,h⟩).group else
    (⟨0,0,0,0,fun _ _ _=>0,fun _ _ _=>0,0,fun _=>0⟩:SelectedGroup)
  let fs:=fun j:ℕ=>if h:j<groupCount lev then (w ⟨j,h⟩).fields else fun _=>0
  have units (g:Fin (groupCount lev)):gs g.val=(w g).group:=by simp [gs,g.isLt]
  have words (g:Fin (groupCount lev)):fs g.val=(w g).fields:=by simp [fs,g.isLt]
  have sz(g:Fin (groupCount lev)):(gs g.val).size=groupSize lev g:=(congrArg SelectedGroup.size (units g)).trans (w g).size
  have ht(g:Fin (groupCount lev)):(gs g.val).height=height lev g:=(congrArg SelectedGroup.height (units g)).trans (w g).high
  refine ⟨gs,fs,⟨sum,?_,?_,?_,?_,?_⟩,partition_actual_runs lev ord a left gs fs R y sz ht upper ?_ ?_,fun g=>⟨sz g,ht g⟩⟩
  · intro j hj;omega
  · intro j hj;exact (ht ⟨j,hj⟩).le.trans (height_le_dimension _ _)
  · intro j hj;let g:Fin (groupCount lev):=⟨j,hj⟩;simpa only [show fs j=(w g).fields from words g] using (w g).natural
  · intro j hj;let g:Fin (groupCount lev):=⟨j,hj⟩
    simpa only [show fs j=(w g).fields from words g,show gs j=(w g).group from units g] using (w g).inputs
  · intro j hj;let g:Fin (groupCount lev):=⟨j,hj⟩
    simpa only [show fs j=(w g).fields from words g,show gs j=(w g).group from units g] using (w g).bounds
  · intro g i hi j;rw [units g];exact (w g).table i hi j
  · intro g j;rw [units g,words g];exact (w g).coord j
end NLARootBatch.ReferenceTransport
end
