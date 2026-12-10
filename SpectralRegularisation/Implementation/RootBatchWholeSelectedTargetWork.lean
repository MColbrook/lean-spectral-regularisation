module

public import SpectralRegularisation.Implementation.RootBatchFrozenTargetOutputWork
public import SpectralRegularisation.Implementation.RootBatchBasisTablePrefixWork
public import SpectralRegularisation.Implementation.RootBatchFinishAccumulatedTargetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient

def evaluateTarget (left : Bool) :=sequenceProgram (targetGroupScan left) finishTarget
def targetReference (a : MachineState) (left : Bool) (gs : ℕ→SelectedGroup) (q : ℕ→ℕ→ℕ) (count i : ℕ) : ℂ:=
  complexWord a.memory (a.indices 132797+2*i)+blockPrefix (frozenValues a left gs q) count i

/-- Every occupied source group and the final packed basis multiply form
one fixed execution. Only the entry state supplies the group and basis
directory entries, bounds and references. -/
theorem evaluate_target_tables (a : MachineState) (pc : a.pc=0) (N count b : ℕ) (N2 : 2≤N) (le : count≤N)
    (left : Bool) (gs : ℕ→SelectedGroup) (q : ℕ→ℕ→ℕ) (book : FrozenTargetGroups a N count left gs q)
    (zero : a.indices 133000=0) (num : a.indices 133002=count) (one : a.indices 133003=1)
    (qb : ℕ→ℕ) (basis : Bool→ℕ→ℕ→ℝ)
    (record : a.indices 133001+21*count+21≤a.indices 132797)
    (natural : ∀ x∈groupNaturalFields,a.memory (a.indices 133001+21*count+x.1)=(qb x.1:ℝ))
    (table : PendingThin (storedScene (groupAt a count) qb) N b N N basis)
    (cols : ∀ p,(storedScene (groupAt a count) qb).indices (columnPort p)+N≤a.indices 132797)
    (bias : ∀ p,(storedScene (groupAt a count) qb).indices (biasPort p)+N≤a.indices 132797)
    (amp : ∀ i<N,‖targetReference a left gs q count i‖≤3) :
    ∃ t f,execute (evaluateTarget left) t a=some f ∧ Halted (evaluateTarget left) f ∧
      t≤groupClockPrefix gs q (a.indices 143000) count+(groupNaturalFields.map (fieldClock qb)).sum+basisProductCost N b+59 ∧
      f.indices 133016=a.indices 133011+4*(N+N) ∧ f.indices 31=f.indices 133016+2*N ∧
      (∀ i<N,‖complexWord f.memory (f.indices 133016+2*i)-
        referenceDot basis (targetReference a left gs q count) N i‖≤1/(10000*(N:ℝ)^8)) ∧
      ∀ x,x<a.indices 133011 → (x<a.indices 132797 ∨ a.indices 132797+2*N≤x) → f.memory x=a.memory x :=by
  obtain ⟨v,g,go,hg,time,err,fr,done⟩:=frozen_target_from_directory a pc N count left gs q book zero num one
  let c:={g with pc:=0}
  have fc : GroupLoopFrame a c N:=⟨fr.large,fr.sum,fr.node,fr.panel,fr.words⟩
  have idx : c.indices 133000=count:=done
  have moved:=frozen_group_scene qb fc idx book.room record
  have qtable:=moved.basis cols bias table
  have dir : c.indices 133001=a.indices 133001:=fc.large _ (by decide) (by decide) (by decide)
  have top : c.indices 133011=a.indices 133011:=fc.large _ (by decide) (by decide) (by decide)
  have qnat (x : ℕ×ℕ) (hx : x∈groupNaturalFields) :
      c.memory (c.indices 133001+21*c.indices 133000+x.1)=(qb x.1:ℝ):=by
    rw [dir,idx]
    have limit : ∀ k∈groupNaturalFields,k.1<15:=by decide +kernel
    have sm:=limit x hx
    have space:=book.room
    rw [fc.words _ (by omega) (Or.inl (by omega))];exact natural x hx
  have diff (i : ℕ) (hi : i<N) : ‖complexWord c.memory (c.indices 132797+2*i)-targetReference a left gs q count i‖≤1/(100000*(N:ℝ)^9):=by
    rw [fc.sum];exact (err i hi).trans (target_accum_error N2 le)
  obtain ⟨u,f,run,hh,clock,out,fin,accurate,old⟩:=finish_accumulated_target c rfl N2 qb basis (targetReference a left gs q count) qnat qtable
    (by rw [fc.sum,top];exact book.room) (fun i hi=>sum_entry_amplitude N2 (amp i hi) (diff i hi)) diff
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hg run,halted_sequence _ _ _ hh,by omega,
    out.trans (by rw [top]),fin,accurate,?_⟩
  · intro x hx outside;exact (old x (top ▸ hx)).trans (fc.words x hx outside)
end NLARootBatch.Packed
end
