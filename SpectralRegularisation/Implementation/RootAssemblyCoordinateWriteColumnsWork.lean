module


public import SpectralRegularisation.Implementation.RootAssemblyCoordinateWriteWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyCoordinateWrite
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramParameters
open NLARootSeedPhysicalGramVector NLAVectorProjectionEuclidean NLAPolynomialDegree

theorem word_eq (n base j i : ℕ) : word n base j i=base+2*(n*i+j) := by unfold word; ring

theorem same_word {n base j l i r u v : ℕ} (hj : j<n) (hl : l<n) (hu : u<2) (hv : v<2)
    (eqn : word n base j i+u=word n base l r+v) : i=r ∧ j=l ∧ u=v := by
  rw [word_eq,word_eq] at eqn
  have e : n*i+j=n*r+l := by omega
  have m:=congrArg (fun a=>a%n) e
  have ej : j=l := by simpa [Nat.add_mod,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hl] using m
  have e' : n*i=n*r := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega:n>0) e',ej,by omega⟩

theorem cleared_frame (n base j : ℕ) (b : ℕ→ℝ) (r a : ℕ)
    (away : ∀ i, i<r → ∀ bit : ℕ, bit<2 → a≠word n base j i+bit) :
    cleared n base j b r a=b a := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have h0 : a≠word n base j r := by simpa using away r (by omega) 0 (by decide)
    have h1 := away r (by omega) 1 (by decide)
    simp [cleared,h0,h1,ih (fun i hi=>away i (by omega))]

theorem cleared_cell {n base j : ℕ} (hj : j<n) (b : ℕ→ℝ) (r i u : ℕ)
    (hi : i<r) (hu : u<2) : cleared n base j b r (word n base j i+u)=0 := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases er : i=r
    · subst r
      interval_cases u <;> simp [cleared]
    · have e0 : word n base j i+u≠word n base j r := by
        intro eqn; exact er (same_word hj hj hu (by decide:0<2) (by simpa using eqn)).1
      have e1 : word n base j i+u≠word n base j r+1 := by
        intro eqn; exact er (same_word hj hj hu (by decide:1<2) eqn).1
      simp [cleared,e0,e1,ih (by omega)]

theorem written_frame (n base : ℕ) (j k : Fin n) (b : ℕ→ℝ) (a : ℕ)
    (away : ∀ i : ℕ, i<n → ∀ bit : ℕ,bit<2 → a≠word n base j.val i+bit) :
    written n base j.val k.val b a=b a := by
  have h0 : a≠word n base j.val k.val := by simpa using away k.val k.isLt 0 (by decide)
  simp [written,h0,cleared_frame n base j.val b n a away]

theorem written_columns (n base : ℕ) (j k : Fin n) (b : ℕ→ℝ) (q : Fin n) :
    matrixColumn n base (written n base j.val k.val b) q=
      Function.update (matrixColumn n base b) j (EuclideanSpace.single k (1:ℂ)) q := by
  classical
  by_cases eq : q=j
  · subst q
    rw [Function.update_self]
    apply PiLp.ext
    intro i
    have pos : base+2*(i.val*n+j.val)=word n base j.val i.val := by rw [word_eq]; ring
    change Complex.mk (written n base j.val k.val b _) (written n base j.val k.val b _) = _
    rw [pos]
    have he (u : ℕ) (hu : u<2) := cleared_cell j.isLt b n i.val u i.isLt hu (base:=base)
    have imag : word n base j.val i.val+1≠word n base j.val k.val := by
      intro eqn;have h:=(same_word j.isLt j.isLt (by decide:1<2) (by decide:0<2) (by simpa using eqn)).2.2;omega
    by_cases ik : i=k
    · subst k; simp [written,he 1 (by decide)];rfl
    · have realN : word n base j.val i.val≠word n base j.val k.val := by
        intro eqn
        exact ik (Fin.ext (same_word j.isLt j.isLt (by decide:0<2) (by decide:0<2) (by simpa using eqn)).1)
      simp [written,imag,realN,he 1 (by decide),by simpa using he 0 (by decide),ik];rfl
  · rw [Function.update_of_ne eq]
    apply PiLp.ext
    intro i
    have pos : base+2*(i.val*n+q.val)=word n base q.val i.val := by rw [word_eq]; ring
    have hf (u : ℕ) (hu : u<2) : written n base j.val k.val b (word n base q.val i.val+u)=b (word n base q.val i.val+u) := by
      apply written_frame
      intro r hr v hv e
      exact eq (Fin.ext (same_word q.isLt j.isLt hu hv e).2.1)
    change Complex.mk (written n base j.val k.val b _) (written n base j.val k.val b _) = Complex.mk (b _) (b _)
    rw [pos]
    exact Complex.ext (by simpa using hf 0 (by decide)) (hf 1 (by decide))

end NLARootAssemblyCoordinateWrite
end
