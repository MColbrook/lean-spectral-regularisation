module

public import SpectralRegularisation.Implementation.RootBatchReferencePairLevelPrefixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 19000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence

theorem visit_pair_level {n lo T B j:ℕ} {x:Fin n→ℂ} {rows:List (Fin n)} {a g:MachineState}
    (data:PairLevelFamily x rows lo T B a) (v:PairLevelPrefix x rows lo T a j g)
    (rad:∀ i,‖x i‖≤2) (cap:j<T+1-lo):
    ∃ t f,execute fineLevelBody t {g with pc:=0}=some f ∧ Halted fineLevelBody f ∧
      t≤rows.length*(38*Nat.clog 2 (n+1)+133)+8 ∧ PairLevelPrefix x rows lo T a (j+1) f:=by
  have inputs:=v.current data cap
  obtain ⟨u,b,go,hb,cost,_,bf,rowsOut,frame,bi,br⟩:=emit_fine_pairs x rows g inputs (by omega) rad v.zero
  obtain ⟨step,halt,reset,level,number,radix,mem,ix,rr⟩:=pair_level_tick b
  have f31:(pairLevelState b).indices 31=b.indices 31:=ix _ (by decide)
  have endp:g.indices 31+2*rows.length=a.indices 31+2*((j+1)*rows.length):=by rw [v.frontier,Nat.add_mul,Nat.one_mul];omega
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hb step,halted_sequence _ _ _ halt,by omega,?_⟩
  refine ⟨number.trans (congrArg (·+1) ((bi _ (by decide)).trans v.offset)),(ix _ (by decide)).trans ((bi _ (by decide)).trans v.height),
    reset,?_,?_,f31.trans (bf.trans endp),?_,?_,?_,?_⟩
  · rw [show (relocateState emitFinePairs.length (pairLevelState b)).indices 190345=b.indices 190345+1 from level,bi _ (by decide),v.level,Nat.add_assoc]
  · rw [show (relocateState emitFinePairs.length (pairLevelState b)).registers 190368=2*b.registers 190368 from radix,
      br _ (by decide),v.radix,←Nat.add_assoc,pow_succ,mul_comm]
  · intro q safe;have s:=safe.2;have a:=safe.1.2;simp at s a
    exact (ix q (by simp;tauto)).trans ((bi q safe.1).trans (v.ix q safe))
  · intro q safe;exact (rr q safe.2).trans ((br q safe.1).trans (v.reals q safe))
  · intro z out;have prev:=v.frontier
    have own:z<g.indices 31 ∨ g.indices 31+2*rows.length≤z:=by omega
    exact (congrFun mem z).trans ((frame z own).trans (v.frame z (by omega)))
  · intro l lt i
    change PairTicket x _ _ _ (pairLevelState b).memory
    rw [mem]
    by_cases now:l=j
    · subst l
      have addr:g.indices 31+2*i.val=a.indices 31+2*(j*rows.length+i.val):=by rw [v.frontier];omega
      simpa only [addr] using rowsOut i
    · have old:l<j:=by omega
      apply (v.tickets l old i).transport
      intro z low hi
      have before:=Nat.mul_le_mul_right rows.length old
      change (l+1)*rows.length≤j*rows.length at before
      rw [Nat.add_mul,Nat.one_mul] at before
      have fit:=i.isLt;have prev:=v.frontier
      apply frame z (Or.inl (by omega))
end NLARootBatch.MomentGeometry
end
