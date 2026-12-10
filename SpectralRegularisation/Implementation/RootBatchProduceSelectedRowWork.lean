module

public import SpectralRegularisation.Implementation.RootBatchSaveSelectedDirectionWork
public import SpectralRegularisation.Implementation.RootBatchSelectedTargetEuclideanWork
public import SpectralRegularisation.Implementation.RootBatchFinalDirectionFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient

def produceSelectedRow (left : Bool) :=sequenceProgram (evaluateTarget left) (saveDirection left)
def storedSelectedRow (s : MachineState) (base N : ℕ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N=>complexWord s.memory (base+2*i.val))

theorem produce_selected_row (a : MachineState) (pc : a.pc=0) (N count b : ℕ) (N2 : 2≤N) (le : count≤N)
    (left : Bool) (gs : ℕ→SelectedGroup) (q : ℕ→ℕ→ℕ) (book : FrozenTargetGroups a N count left gs q)
    (zero : a.indices 133000=0) (num : a.indices 133002=count) (one : a.indices 133003=1)
    (qb : ℕ→ℕ) (basis : Bool→ℕ→ℕ→ℝ)
    (record : a.indices 133001+21*count+21≤a.indices 132797)
    (natural : ∀ x∈groupNaturalFields,a.memory (a.indices 133001+21*count+x.1)=(qb x.1:ℝ))
    (table : PendingThin (storedScene (groupAt a count) qb) N b N N basis)
    (cols : ∀ p,(storedScene (groupAt a count) qb).indices (columnPort p)+N≤a.indices 132797)
    (bias : ∀ p,(storedScene (groupAt a count) qb).indices (biasPort p)+N≤a.indices 132797)
    (amp : ∀ i<N,‖targetReference a left gs q count i‖≤3)
    (precision : Fin N→ℕ) (coordinates : Fin N→ℂ) (original approximant : Fin N→EuclideanSpace ℂ (Fin N))
    (budget : ∀ i,(2*N)^4≤2^(precision i)) (bound : ∀ i,‖coordinates i‖≤2*groupScale (precision i))
    (columns : ∀ i,‖approximant i-original i‖≤1/(groupScale (precision i))^8)
    (identify : representedTarget a left N count gs q basis=∑ i,coordinates i • approximant i)
    (dim : a.indices 133012=N) (panel : directionSlot a left+2*N≤a.indices 132797) :
    ∃ t f,execute (produceSelectedRow left) t a=some f ∧ Halted (produceSelectedRow left) f ∧
      t≤groupClockPrefix gs q (a.indices 143000) count+(groupNaturalFields.map (fieldClock qb)).sum+basisProductCost N b+12*N+84 ∧
      ‖storedSelectedRow f (directionSlot a left) N-(∑ i,coordinates i • original i)‖≤1/(10000*(N:ℝ)^4) ∧
      ‖storedSelectedRow f (directionSlot a left) N-(∑ i,coordinates i • original i)‖<((N:ℝ)^3)⁻¹ ∧
      (∀ x,x<a.indices 132797 → (x<directionSlot a left ∨ directionSlot a left+2*N≤x) → f.memory x=a.memory x) ∧
      (∀ k,133017≤k → f.indices k=a.indices k) ∧ f.indices 31=a.indices 133011+4*(N+N)+2*N :=by
  obtain ⟨s,g,go,hg,clock,ptr,top,err,strict,old⟩:=selected_target_euclidean a pc N count b N2 le left gs q book zero num one
    qb basis record natural table cols bias amp precision coordinates original approximant budget bound columns identify
  let c:={g with pc:=0}
  obtain ⟨high,nstable⟩:=evaluate_target_persistent_indices left go
  have cd : c.indices 133012=N:=nstable.trans dim
  have ch : directionSlot c left=directionSlot a left:=by
    unfold directionSlot
    have kp : 133017≤directionPanel left:=by cases left <;> decide +kernel
    change g.indices (directionPanel left)+2*(g.indices 143010*g.indices 133012)=_
    rw [high _ kp,high 143010 (by decide),nstable]
  have room:=book.room
  obtain ⟨u,f,save,hf,cost,result,kept,ix,fend⟩:=save_selected_direction c rfl left
    (by rw [ch,cd];change _≤g.indices 133016;rw [ptr];omega)
  have eq : storedSelectedRow f (directionSlot a left) N=recordedTarget g N:=by
    ext i
    change complexWord f.memory (directionSlot a left+2*i.val)=complexWord g.memory (g.indices 133016+2*i.val)
    rw [←ch];exact result i.val (cd ▸ i.isLt)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hg save,halted_sequence _ _ _ hf,?_,?_,?_,?_,?_,?_⟩
  · rw [cd] at cost;omega
  · exact eq ▸ err
  · exact eq ▸ strict
  · intro x hx outside
    exact (kept x (by rw [ch,cd];exact outside)).trans (old x (by omega) (Or.inl hx))
  · intro k hk;exact (ix k (by omega)).trans (high k hk)
  · change f.indices 31=_;exact fend.trans (top.trans (by rw [ptr]))
end NLARootBatch.Packed
end
