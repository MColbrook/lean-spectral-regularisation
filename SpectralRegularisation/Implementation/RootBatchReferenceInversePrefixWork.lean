module

public import SpectralRegularisation.Implementation.RootBatchReferenceScatterInverseSlotWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver NLANaturalIndexCode
def StoredInverse {n:ℕ} (xs:List (Fin n)) (base:ℕ) (mem:ℕ→ℝ):Prop:=
  ∀ j (hj:j<xs.length),mem (base+xs[j].val)=(j:ℝ)
structure InversePrefix {n:ℕ} (xs:List (Fin n)) (B P:ℕ) (a:MachineState) (j:ℕ) (s:MachineState):Prop where
  pos:s.registers 191001=(j:ℝ)
  active:∀ i (hi:i<j) (bound:i<xs.length),s.memory (B+xs[i].val)=(i:ℝ)
  outside:∀ y,y<B ∨ B+n≤y → s.memory y=a.memory y
  indices:∀ k,inverseIndexKept k → k≠181220 → k≠183048 → s.indices k=a.indices k
  reals:∀ k,inverseRealKept k → s.registers k=a.registers k

theorem scatter_inverse_step {n:ℕ} (xs:List (Fin n)) (B P:ℕ) (a:MachineState)
    (nodup:xs.Nodup) (words:StoredOrdinals xs P a.memory) (room:P+xs.length≤B)
    (dst:a.indices 191000=B) (src:a.indices 190480=P):
    StepContract scatterInverseSlot xs.length (InversePrefix xs B P a) (fun _=>21+11*Nat.clog 2 (n+1)):=by
  intro j cap s head hist
  let q:=xs[j]
  have X:s.indices 190480=P:=(hist.indices 190480 (by decide) (by decide) (by decide)).trans src
  have Y:s.indices 191000=B:=(hist.indices 191000 (by decide) (by decide) (by decide)).trans dst
  have lab:s.memory (s.indices 190480+s.indices 181220)=(q.val:ℝ):=by
    rw [X,head.number,hist.outside _ (Or.inl (by omega))];exact words j cap
  obtain ⟨u,f,ex,hf,clock,put,next,ix,rx⟩:=scatter_inverse_slot s head.pc q.val lab
  rw [Y,hist.pos] at put
  have m:q.val+1≤n+1:=by have qq:=q.isLt;omega
  have H:Nat.clog 2 (q.val+1)≤Nat.clog 2 (n+1):=Nat.clog_mono_right 2 m
  refine ⟨_,_,ex,hf,(ix 181220 (by decide)).trans head.number,(ix 180012 (by decide)).trans head.count,
    (ix 183048 (by decide)).trans head.one,?_,clock.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 11 H) 21)⟩
  refine ⟨by change f.registers 191001=_;rw [next,hist.pos];push_cast;ring,?_,?_,?_,?_⟩
  · intro i earlier fit;change f.memory (B+xs[i].val)=_;rw [put]
    rcases Nat.eq_or_lt_of_le (show i≤j by omega) with eq|lt
    · subst i;exact Function.update_self _ _ _
    · have neq:xs[i]≠q:=by
        intro same
        have ids: i=j:=by
          have e:=nodup.injective_get (show xs.get ⟨i,fit⟩=xs.get ⟨j,cap⟩ from same)
          exact congrArg Fin.val e
        omega
      have diff:B+xs[i].val≠B+q.val:=by intro eq;apply neq;apply Fin.ext;omega
      rw [Function.update_of_ne diff];exact hist.active i lt fit
  · intro y far;change f.memory y=_;rw [put]
    have bound:=q.isLt
    rw [Function.update_of_ne (show y≠B+q.val by omega)]
    exact hist.outside y far
  · intro k keep diff bound
    simpa only [afterGroup,Function.update_of_ne diff] using (ix k keep).trans (hist.indices k keep diff bound)
  · intro k keep;exact (rx k keep).trans (hist.reals k keep)
end NLARootBatch.MomentGeometry
end
