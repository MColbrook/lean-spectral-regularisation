module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorCompactionDataWork

@[expose] public section

/-! Ordered embedding extension for the actually executed positive scan
branch. This proof-side map is constructed by appending the current
original column; no runtime selected-index array is introduced. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorCompactionEmbedding

def extend {q r : ℕ} (f : Fin q → Fin r) (j : ℕ) (hj : j < r) : Fin (q+1) → Fin r :=
  fun t=>if ht : t.val < q then f ⟨t.val,ht⟩ else ⟨j,hj⟩

theorem extend_castSucc {q r : ℕ} (f : Fin q → Fin r) (j : ℕ) (hj : j < r) (t : Fin q) :
    extend f j hj t.castSucc=f t := by
  simp [extend,t.isLt]

theorem extend_last {q r : ℕ} (f : Fin q → Fin r) (j : ℕ) (hj : j < r) :
    extend f j hj (Fin.last q)=⟨j,hj⟩ := by simp [extend]

theorem extend_injective {q r : ℕ} (f : Fin q → Fin r) (j : ℕ) (hj : j < r)
    (hInj : Function.Injective f) (hRange : ∀ t : Fin q,(f t).val < j) :
    Function.Injective (extend f j hj) := by
  intro a b h
  by_cases ha : a.val < q
  · by_cases hb : b.val < q
    · have he : f ⟨a.val,ha⟩=f ⟨b.val,hb⟩:=by simpa [extend,ha,hb] using h
      exact Fin.ext (congrArg (fun t : Fin q=>t.val) (hInj he))
    · have he : f ⟨a.val,ha⟩=⟨j,hj⟩:=by simpa [extend,ha,hb] using h
      have he0:=congrArg Fin.val he
      change (f ⟨a.val,ha⟩).val=j at he0
      have hr:=hRange ⟨a.val,ha⟩
      omega
  · by_cases hb : b.val < q
    · have he : (⟨j,hj⟩ : Fin r)=f ⟨b.val,hb⟩:=by simpa [extend,ha,hb] using h
      have he0:=congrArg Fin.val he
      change j=(f ⟨b.val,hb⟩).val at he0
      have hr:=hRange ⟨b.val,hb⟩
      omega
    · apply Fin.ext
      have ha0:=a.isLt
      have hb0:=b.isLt
      omega

theorem extend_ordered {q r : ℕ} (f : Fin q → Fin r) (j : ℕ) (hj : j < r)
    (hOrdered : ∀ a b : Fin q,a.val < b.val → (f a).val < (f b).val)
    (hRange : ∀ t : Fin q,(f t).val < j) :
    ∀ a b : Fin (q+1),a.val < b.val → (extend f j hj a).val < (extend f j hj b).val := by
  intro a b hab
  have ha : a.val < q := by have hb0:=b.isLt;omega
  by_cases hb : b.val < q
  · simpa [extend,ha,hb] using hOrdered ⟨a.val,ha⟩ ⟨b.val,hb⟩ hab
  · simpa [extend,ha,hb] using hRange ⟨a.val,ha⟩

theorem extend_range {q r : ℕ} (f : Fin q → Fin r) (j : ℕ) (hj : j < r)
    (hRange : ∀ t : Fin q,(f t).val < j) :
    ∀ t : Fin (q+1),(extend f j hj t).val < j+1 := by
  intro t
  by_cases ht : t.val < q
  · have h:=hRange ⟨t.val,ht⟩
    simpa [extend,ht] using Nat.lt_succ_of_lt h
  · simp [extend,ht]

theorem extend_positive {q r : ℕ} (f : Fin q → Fin r) (j : ℕ) (hj : j < r) (flag : Fin r → ℝ)
    (hOld : ∀ t : Fin q,0 < flag (f t)) (hNew : 0 < flag ⟨j,hj⟩) :
    ∀ t : Fin (q+1),0 < flag (extend f j hj t) := by
  intro t
  by_cases ht : t.val < q
  · simpa [extend,ht] using hOld ⟨t.val,ht⟩
  · simpa [extend,ht] using hNew

theorem extend_coverage {q r : ℕ} (f : Fin q → Fin r) (j : ℕ) (hj : j < r) (flag : Fin r → ℝ)
    (hOld : ∀ k : Fin r,k.val < j → 0 < flag k → ∃ t : Fin q,f t=k) :
    ∀ k : Fin r,k.val < j+1 → 0 < flag k → ∃ t : Fin (q+1),extend f j hj t=k := by
  intro k hk hpos
  by_cases he : k.val < j
  · obtain ⟨t,ht⟩:=hOld k he hpos
    exact ⟨t.castSucc,(extend_castSucc f j hj t).trans ht⟩
  · refine ⟨Fin.last q,?_⟩
    rw [extend_last]
    apply Fin.ext
    change j=k.val
    omega

end NLALocalIterationLowNumeratorCompactionEmbedding
end
