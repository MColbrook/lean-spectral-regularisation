module

public import SpectralRegularisation.Implementation.RootAssemblyMomentPairBlockHeadersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation
open scoped BigOperators

theorem commit_moment_beta {a s f g:MachineState}{n q b:ℕ}{U X:ℕ→ℕ→ℂ}
    (history:MomentBlockPrefix a n q U X b s)(inside:b<q)
    (rows:momentRowOffset a+q≤a.indices 192101)(cols:momentColOffset a+q≤a.indices 192101)
    (arena:a.indices 192100+2*(a.indices 192101)^2≤a.indices 31)
    (computed:MomentColumnPrefix s n U (X b) q f)(stable:∀z,z<s.indices 31 → (∀i,i<q → z≠momentColumnAddress s i ∧ z≠momentColumnAddress s i+1) → f.memory z=s.memory z)
    (next:g.indices 192405=b+1)(mem:g.memory=f.memory)(re:g.registers=f.registers)
    (ix:∀k,k≠192405 → k≠192431 → g.indices k=f.indices k):
    MomentBlockPrefix a n q U X (b+1) g:=by
  have grow:a.indices 31≤s.indices 31:=by rw [history.front];omega
  have safe (z:ℕ)(small:z<a.indices 31)(rest:∀i,i<q → z≠momentBlockAddress a i b ∧ z≠momentBlockAddress a i b+1):
      g.memory z=s.memory z:=by
    apply (congrFun mem z).trans
    apply stable z (small.trans_le grow)
    intro i hi;rw [history.address i];exact rest i hi
  refine ⟨next,?_,?_,?_,?_,?_,?_⟩
  · rw [ix 31 (by decide) (by decide),computed.front,history.front];ring
  · intro k priv notUsed
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at notUsed
    obtain ⟨v,u,w,z⟩:=notUsed
    exact (ix k v z).trans ((computed.indices k priv u w).trans
      (history.indices k priv (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];exact ⟨v,u,w,z⟩)))
  · intro k priv;exact (congrFun re k).trans ((computed.registers k priv).trans (history.registers k priv))
  · intro z lt read
    have eq:pairMomentReadSafe s z:=by
      obtain ⟨_,dim,base,_,_⟩:=history.headers
      simpa only [pairMomentReadSafe,base,dim] using read
    exact (congrFun mem z).trans ((computed.original z (lt.trans_le grow) eq).trans (history.outside z lt read))
  · intro z lt prior
    exact (safe z lt (prior b (Nat.lt_succ_self b))).trans (history.retained z lt (fun v hv=>prior v (by omega)))
  · intro v hv j hj
    by_cases was:v=b
    · subst v;rw [mem,←history.address j];exact computed.done j hj
    · have bv:v<b:=by omega
      have live:=moment_block_live a hj (bv.trans inside) rows cols arena
      let atOld:=momentBlockAddress a j v
      have diff(x:ℕ)(xx:x<2):g.memory (atOld+x)=s.memory (atOld+x):=by
        apply safe _ (by dsimp only [atOld];omega)
        intro i hi
        have real:=moment_block_disjoint a (i:=j) (j:=i) (left:=x) (right:=0) (bv.trans inside) inside was cols xx (by decide)
        have imag:=moment_block_disjoint a (i:=j) (j:=i) (left:=x) (right:=1) (bv.trans inside) inside was cols xx (by decide)
        exact ⟨by simpa only [Nat.add_zero] using real,imag⟩
      have old0:g.memory atOld=s.memory atOld:=by simpa only [Nat.add_zero] using diff 0 (by decide)
      have old1:=diff 1 (by decide)
      have val:NLAPolynomialDegree.readComplex g.memory atOld 0=NLAPolynomialDegree.readComplex s.memory atOld 0:=by
        simp only [NLAPolynomialDegree.readComplex,Nat.mul_zero,Nat.add_zero,old0,old1]
      exact val.trans (history.done v bv j hj)
end NLARootBatch.MomentConstruction
end
