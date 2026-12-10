module

public import SpectralRegularisation.Implementation.RootBatchReferenceHeapLeafWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.GroupDriver NLANaturalIndexCode
def leafIdxChanges:List ℕ:=[181220,183048,190373,190374]
def LeafPrefix (n P B ptr:ℕ) (R:ℝ) (a:MachineState) (j:ℕ) (s:MachineState):Prop:=
  (∀ i,i<j → s.memory (B+P+i)=physicalLeafValue n ptr R a.memory i) ∧
  (∀ z,z<B+P ∨ B+P+j≤z → s.memory z=a.memory z) ∧
  (∀ k,k∉leafIdxChanges → s.indices k=a.indices k) ∧
  ∀ k,k≠190374 → k≠190375 → s.registers k=a.registers k

theorem heap_leaf_step (n P B ptr:ℕ) (R:ℝ) (a:MachineState) (size:a.indices 190365=P)
    (dest:a.indices 190362=B) (dim:a.indices 114310=n) (sorted:a.indices 114352=ptr)
    (rad:a.registers 190368=R) (space:ptr+3*n≤B+P):
    StepContract writeHeapLeaf P (LeafPrefix n P B ptr R a) (fun _=>12):=by
  intro j more s atJ hist
  obtain ⟨past,away,ix,rx⟩:=hist
  obtain ⟨t,f,run,halt,price,mem,index,regs⟩:=write_heap_leaf s atJ.pc atJ.one
  rw [(ix _ (by decide)).trans size,(ix _ (by decide)).trans dest,(ix _ (by decide)).trans dim,
    (ix _ (by decide)).trans sorted,(rx _ (by decide) (by decide)).trans rad,atJ.number] at mem
  have old:physicalLeafValue n ptr R s.memory j=physicalLeafValue n ptr R a.memory j:=by
    unfold physicalLeafValue;split
    · next short=>rw [away _ (Or.inl (by omega)),away _ (Or.inl (by omega))]
    · rfl
  rw [old] at mem
  refine ⟨_,_,run,halt,(index _ (by decide) (by decide)).trans atJ.number,
    (index _ (by decide) (by decide)).trans atJ.count,(index _ (by decide) (by decide)).trans atJ.one,?_,price⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro i bound;change f.memory (B+P+i)=_;rw [mem]
    rcases Nat.eq_or_lt_of_le (show i≤j by omega) with eq|lt
    · subst i;exact Function.update_self _ _ _
    · rw [Function.update_of_ne (show B+P+i≠B+P+j by omega)];exact past i lt
  · intro z out;change f.memory z=_;rw [mem,Function.update_of_ne (show z≠B+P+j by omega)]
    exact away _ (by omega)
  · intro k out
    have k0:k≠181220:=by intro eq;subst k;exact out (by decide)
    have k1:k≠190373:=by intro eq;subst k;exact out (by decide)
    have k2:k≠190374:=by intro eq;subst k;exact out (by decide)
    exact (after_group_index_frame _ _ k0).trans ((index _ k1 k2).trans (ix _ out))
  · intro k h1 h2;exact (regs k h1 h2).trans (rx k h1 h2)

theorem fill_heap_leaves (a:MachineState) (pc:a.pc=0) (P n:ℕ)
    (count:a.indices 180012=P) (size:a.indices 190365=P) (dim:a.indices 114310=n)
    (space:a.indices 114352+3*n≤a.indices 190362+P):
    ∃ t f,execute (countedGroups writeHeapLeaf) t a=some f ∧ Halted (countedGroups writeHeapLeaf) f ∧ t≤14*P+4 ∧
      (∀ j,j<P → f.memory (a.indices 190362+P+j)=physicalLeafValue n (a.indices 114352) (a.registers 190368) a.memory j) ∧
      (∀ z,z<a.indices 190362+P ∨ a.indices 190362+P+P≤z → f.memory z=a.memory z) ∧
      (∀ k,k∉leafIdxChanges → f.indices k=a.indices k) ∧ ∀ k,k≠190374 → k≠190375 → f.registers k=a.registers k:=by
  have ini:LeafPrefix n P (a.indices 190362) (a.indices 114352) (a.registers 190368) a 0 (groupStart a):=by
    refine ⟨by intro i hi;omega,?_,?_,?_⟩
    · intro z _;exact congrFun (run_memory groupSetup a) z
    · intro k out;have h1:k≠181220:=by intro eq;subst k;exact out (by decide)
      have h2:k≠183048:=by intro eq;subst k;exact out (by decide)
      simp [groupStart,groupSetup,run,applyAssignment,destination,value,Function.update_apply,h1,h2]
    · intro k _ _;exact congrFun (run_reals groupSetup a) k
  obtain ⟨times,f,_,_,_,hist,ex,halt,cost⟩:=execute_counted_groups _ P _ _
    (heap_leaf_step n P _ _ _ a size rfl dim rfl rfl space) a pc count ini
  obtain ⟨full,mem,ix,rx⟩:=hist
  refine ⟨_,_,ex,halt,?_,full,mem,ix,rx⟩
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at cost;omega
end NLARootBatch.MomentGeometry
end
