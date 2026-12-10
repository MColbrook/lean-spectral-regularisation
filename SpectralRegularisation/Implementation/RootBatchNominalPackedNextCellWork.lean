module

public import SpectralRegularisation.Implementation.RootBatchNominalPackingLayoutWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.Log.Nominal
open DeterministicSpectralRegularisation NLAPolynomialDegree
structure Ports (z:Layout)(s:MachineState):Prop where
  dim:s.indices 187700=z.n
  count:s.indices 187701=z.k
  bank:s.indices 187702=z.bank
  left:s.indices 187703=z.left
  right:s.indices 187704=z.right
  one:s.indices 187707=1
  stride:s.indices 187709=6*z.n+2
  u:s.indices 187710=2+4*z.n
theorem source_locations {z:Layout}{s:MachineState}(p:Ports z s)(j i:ℕ)(r:s.indices 187705=j)(c:s.indices 187706=i):
    recordPtr s=recordBase z.n z.bank j ∧ uPtr s=recordBase z.n z.bank j+2+4*z.n+i ∧
    vPtr s=recordBase z.n z.bank j+2+5*z.n+i ∧ leftPtr s=z.leftAt j i ∧ rightPtr s=z.rightAt j i:=by
  simp [recordPtr,uPtr,vPtr,leftPtr,rightPtr,Layout.leftAt,Layout.rightAt,recordBase,
    p.dim,p.count,p.bank,p.left,p.right,p.stride,p.u,r,c,Nat.mul_comm]
  all_goals omega
theorem term_under_input (z:Layout)(j:Fin z.k)(i:Fin z.n):
    recordBase z.n z.bank j.val+2+5*z.n+i.val < z.left:=by
  have g:=Nat.mul_le_mul_right (6*z.n+2) (show j.val+1 ≤ z.k from j.isLt)
  rw [Nat.add_mul,one_mul] at g
  have h:=z.input;have hi:=i.isLt
  unfold recordBase at h ⊢;rw [Nat.mul_comm (6*z.n+2) z.k] at h;rw [Nat.mul_comm (6*z.n+2) j.val];omega
theorem same_complex0 {m v:ℕ→ℝ}{x:ℕ}(h:m x=v x)(t:m (x+1)=v (x+1)):
    NLAPolynomialDegree.readComplex m x 0=NLAPolynomialDegree.readComplex v x 0:=by
  apply Complex.ext
  · simpa [NLAPolynomialDegree.readComplex] using h
  · simpa [NLAPolynomialDegree.readComplex] using t
theorem next_words {z:Layout}{s:MachineState}{src:ℕ→ℝ}(p:Ports z s)(j:Fin z.k)(i:Fin z.n)
    (r:s.indices 187705=j.val)(c:s.indices 187706=i.val)(I:Filled z src s.memory j.val i.val):
    Filled z src (cellMemory s) j.val (i.val+1):=by
  obtain ⟨p0,u,v,l,r'⟩:=source_locations p j.val i.val r c
  have span:=slots_separate z j.isLt i.isLt
  have sep:leftPtr s+2 ≤ rightPtr s:=by rw [l,r'];omega
  obtain ⟨wl,wr,out⟩:=cell_word_values s sep
  have bound:=term_under_input z j i
  have valEq:((⟨s.memory (recordPtr s),s.memory (recordPtr s+1)⟩:ℂ)*(s.memory (uPtr s):ℂ),(s.memory (vPtr s):ℂ))=z.value src j.val i:=by
    simp only [Layout.value,storedTerm,p0,u,v]
    rw [I.old _ (Or.inl (by omega)),I.old _ (Or.inl (by omega)),I.old _ (Or.inl (by omega)),I.old _ (Or.inl (by omega))]
  refine ⟨?_,?_⟩
  · intro a b visited
    by_cases ij:a.val=j.val ∧ b.val=i.val
    · obtain ⟨h1,h2⟩:=ij
      have aj:a=j:=Fin.ext h1
      have bi:b=i:=Fin.ext h2
      subst a;subst b
      rw [←l,←r',←valEq]
      exact ⟨wl,wr⟩
    · have pri:Before j.val i.val a.val b.val:=by unfold Before at visited ⊢;omega
      have ne:a.val≠j.val ∨ b.val≠i.val:=by omega
      obtain ⟨aa,bb⟩:=unequal_slots z j.isLt i.isLt a.isLt b.isLt ne
      have prev:=I.words a b pri
      have rs:=slots_separate z a.isLt b.isLt
      have away (x:ℕ)(h1:x < z.leftAt j.val i.val ∨ z.leftAt j.val i.val+2 ≤ x)
          (h2:x < z.rightAt j.val i.val ∨ z.rightAt j.val i.val+2 ≤ x):cellMemory s x=s.memory x:=out x (l.symm ▸ h1) (r'.symm ▸ h2)
      refine ⟨(same_complex0 (away _ (by omega) (by omega)) (away _ (by omega) (by omega))).trans prev.1,?_⟩
      exact (same_complex0 (away _ (by omega) (by omega)) (away _ (by omega) (by omega))).trans prev.2
  · intro x hx;apply Eq.trans _ (I.old x hx);apply out
    · rw [l];omega
    · rw [r'];omega
end NLARootBatch.Log.Nominal
end
