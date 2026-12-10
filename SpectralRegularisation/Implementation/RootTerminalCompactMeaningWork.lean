module

public import SpectralRegularisation.Implementation.RootTerminalCompactCopiesWork
public import SpectralRegularisation.Implementation.RootTerminalCompactPlanWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootTerminalCompact
open DeterministicSpectralRegularisation

theorem plan_conditions {n front : ℕ} (i : ℕ→ℕ) (p : PlanWords n front i)
    (sp : NLARootReferenceContinuation.StoredSpans n i) (f : i 31=front) :
    ∀ q∈plan,q.safe ∧ (i q.target+i q.count ≤ i q.source ∨ i q.source+i q.count ≤ i q.target) := by
  have E:=sp.proxy;have X:=sp.right;have W:=sp.inverse;have V:=sp.nodes;have B:=sp.current
  change i 118000+squareWords n ≤ i 31 at E
  change i 120002+squareWords n ≤ i 31 at X
  change i 120003+squareWords n ≤ i 31 at W
  change i 120004+vectorWords n ≤ i 31 at V
  change i 120001+squareWords n ≤ i 31 at B
  intro q hq
  simp only [plan,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with h|h|h|h|h|h <;> subst q <;>
    simp [CopySlots.safe,p.zero,p.square,p.vector,p.elo,p.xhi,p.whi,p.lhi,p.bhi,p.total,compactEnd] <;> omega

theorem clock_plan {n front : ℕ} {i : ℕ→ℕ} (p : PlanWords n front i) :
    copyClock i plan ≤ 12*compactEnd n+72 := by
  simp only [plan,copyClock,p.square,p.vector,p.total,compactEnd]
  omega

theorem copy_inside (m : ℕ→ℝ) (count source target j : ℕ) (hj : j<count) :
    copyMemory m count source target (target+j)=m (source+j) := by
  simp [copyMemory,hj]
theorem copy_outside (m : ℕ→ℝ) (count source target j : ℕ) (hj : j<target ∨ target+count≤j) :
    copyMemory m count source target j=m j := by
  simp only [copyMemory,if_neg (show ¬(target≤j ∧ j<target+count) by omega)]

structure CopiedArrays (n : ℕ) (i : ℕ→ℕ) (old new : ℕ→ℝ) : Prop where
  proxy : ∀ j,j<squareWords n → new j=old (i 118000+j)
  right : ∀ j,j<squareWords n → new (squareWords n+j)=old (i 120002+j)
  inverse : ∀ j,j<squareWords n → new (2*squareWords n+j)=old (i 120003+j)
  nodes : ∀ j,j<vectorWords n → new (3*squareWords n+j)=old (i 120004+j)
  current : ∀ j,j<squareWords n → new (3*squareWords n+vectorWords n+j)=old (i 120001+j)

theorem plan_contents {n front : ℕ} (i : ℕ→ℕ) (p : PlanWords n front i)
    (sp : NLARootReferenceContinuation.StoredSpans n i) (f : i 31=front) (m : ℕ→ℝ) :
    CopiedArrays n i m (copyList i m plan) := by
  let a:=squareWords n
  let l:=vectorWords n
  let total:=compactEnd n
  let top:=front+total
  have totalEq : total=4*a+l:=rfl
  have E : i 118000+a≤front:=f ▸ sp.proxy
  have X : i 120002+a≤front:=f ▸ sp.right
  have W : i 120003+a≤front:=f ▸ sp.inverse
  have V : i 120004+l≤front:=f ▸ sp.nodes
  have B : i 120001+a≤front:=f ▸ sp.current
  let me:=copyMemory m a (i 118000) top
  let mx:=copyMemory me a (i 120002) (top+a)
  let mw:=copyMemory mx a (i 120003) (top+2*a)
  let ml:=copyMemory mw l (i 120004) (top+3*a)
  let mb:=copyMemory ml a (i 120001) (top+(3*a+l))
  have words : copyList i m plan=copyMemory mb total top 0:=by
    simp only [plan,copyList,p.square,p.vector,p.elo,p.xhi,p.whi,p.lhi,p.bhi,p.total,p.zero]
    rfl
  have below : front≤top:=by dsimp only [top];omega
  have oldE (j : ℕ) (h : j<front) : me j=m j:=copy_outside _ _ _ _ _ (Or.inl (h.trans_le below))
  have oldX (j : ℕ) (h : j<front) : mx j=m j:=(copy_outside _ _ _ _ _ (Or.inl (by omega))).trans (oldE j h)
  have oldW (j : ℕ) (h : j<front) : mw j=m j:=(copy_outside _ _ _ _ _ (Or.inl (by omega))).trans (oldX j h)
  have oldL (j : ℕ) (h : j<front) : ml j=m j:=(copy_outside _ _ _ _ _ (Or.inl (by omega))).trans (oldW j h)
  have last (j : ℕ) (hj : j<total) : copyMemory mb total top 0 j=mb (top+j):=by
    simpa only [zero_add] using copy_inside mb total top 0 j hj
  rw [words]
  constructor <;> intro j hj
  all_goals simp only [←show a=squareWords n from rfl,←show l=vectorWords n from rfl] at hj ⊢
  all_goals rw [last _ (by omega)]
  · exact (copy_outside _ _ _ _ _ (Or.inl (by omega))).trans ((copy_outside _ _ _ _ _ (Or.inl (by omega))).trans
      ((copy_outside _ _ _ _ _ (Or.inl (by omega))).trans ((copy_outside _ _ _ _ _ (Or.inl (by omega))).trans (copy_inside m _ _ _ j hj))))
  · rw [show top+(a+j)=top+a+j by omega]
    exact (copy_outside _ _ _ _ _ (Or.inl (by omega))).trans ((copy_outside _ _ _ _ _ (Or.inl (by omega))).trans
      ((copy_outside _ _ _ _ _ (Or.inl (by omega))).trans ((copy_inside me _ _ _ j hj).trans (oldE _ (by omega)))))
  · rw [show top+(2*a+j)=top+2*a+j by omega]
    exact (copy_outside _ _ _ _ _ (Or.inl (by omega))).trans ((copy_outside _ _ _ _ _ (Or.inl (by omega))).trans
      ((copy_inside mx _ _ _ j hj).trans (oldX _ (by omega))))
  · rw [show top+(3*a+j)=top+3*a+j by omega]
    exact (copy_outside _ _ _ _ _ (Or.inl (by omega))).trans ((copy_inside mw _ _ _ j hj).trans (oldW _ (by omega)))
  · rw [show top+(3*a+l+j)=top+(3*a+l)+j by omega]
    exact (copy_inside ml _ _ _ j hj).trans (oldL _ (by omega))
#print axioms plan_conditions
#print axioms plan_contents
end NLARootTerminalCompact
end

