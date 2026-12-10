module


public import SpectralRegularisation.Implementation.RootAssemblyCoordinateRoundWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyRetainedLabels
open scoped Classical

def labels {n : ℕ} (score : Fin n → ℝ) (bound : ℝ) : ℕ → List (Fin n)
  | 0 => []
  | q+1 => if h : q<n then
      if score ⟨q,h⟩≤bound then labels score bound q++[⟨q,h⟩] else labels score bound q
    else labels score bound q

theorem kept {n : ℕ} (score : Fin n → ℝ) (bound : ℝ) (q : ℕ) (k : Fin n) :
    k∈labels score bound q ↔ k.val<q ∧ score k≤bound := by
  induction q with
  | zero=>simp [labels]
  | succ q ih=>
    by_cases h : q<n
    · let t : Fin n:=⟨q,h⟩
      by_cases yes : score t≤bound
      · change score ⟨q,h⟩≤bound at yes
        simp only [labels,dite_eq_left h,ite_eq_left yes,List.mem_append,List.mem_singleton,ih]
        constructor
        · rintro (old|rfl)
          · exact ⟨by omega,old.2⟩
          · exact ⟨by simp,yes⟩
        · rintro ⟨less,bnd⟩
          by_cases old : k.val<q
          · exact Or.inl ⟨old,bnd⟩
          · exact Or.inr (Fin.ext (show k.val=q by omega))
      · change ¬score ⟨q,h⟩≤bound at yes
        simp only [labels,dite_eq_left h,ite_eq_right yes,ih]
        constructor
        · rintro ⟨old,bnd⟩;exact ⟨by omega,bnd⟩
        · rintro ⟨less,bnd⟩
          refine ⟨?_,bnd⟩
          by_contra! bad
          have eq : k=t := Fin.ext (show k.val=q by omega)
          change ¬score t≤bound at yes
          exact yes (eq ▸ bnd)
    · simp only [labels,dite_eq_right h,ih]
      have a : k.val<q := by have := k.isLt;omega
      have b : k.val<q+1 := by omega
      simp [a,b]

theorem ordered {n : ℕ} (score : Fin n → ℝ) (bound : ℝ) (q : ℕ) :
    (labels score bound q).Pairwise (·<·) := by
  induction q with
  | zero => simp [labels]
  | succ q ih =>
    by_cases h : q<n
    · simp only [labels,dite_eq_left h]
      split_ifs
      · apply List.pairwise_append.mpr
        refine ⟨ih,by simp,?_⟩
        intro k hk i hi
        rcases List.mem_singleton.mp hi with rfl
        exact ((kept score bound q k).mp hk).1
      · exact ih
    · simpa [labels,h] using ih

theorem count_le {n : ℕ} (score : Fin n → ℝ) (bound : ℝ) (q : ℕ) :
    (labels score bound q).length≤q := by
  induction q with
  | zero => simp [labels]
  | succ q ih =>
    simp only [labels]
    split_ifs <;> simp_all <;> omega

def embed {n : ℕ} (score : Fin n → ℝ) (bound : ℝ) (q : ℕ) :
    Fin (labels score bound q).length ↪ Fin n where
  toFun := (labels score bound q).get
  inj' := (show StrictMono (labels score bound q).get from fun _ _ h=>(ordered score bound q).rel_get_of_lt h).injective

theorem embedding_spec {n : ℕ} (score : Fin n → ℝ) (bound : ℝ) (q : ℕ) :
    StrictMono (embed score bound q) ∧ ∀ i : Fin n, (∃ j,embed score bound q j=i) ↔ i.val<q ∧ score i≤bound :=
  ⟨fun _ _ h=>(ordered score bound q).rel_get_of_lt h,fun i=>List.mem_iff_get.symm.trans (kept score bound q i)⟩

end NLARootAssemblyRetainedLabels
end
