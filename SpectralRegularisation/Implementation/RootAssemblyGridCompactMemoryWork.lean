module


public import SpectralRegularisation.Implementation.RootAssemblyGridCompactOneWork
public import SpectralRegularisation.Implementation.RootAssemblyRetainedLabelsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridCompact
open DeterministicSpectralRegularisation

structure Packed {n : ℕ} (initial mem : ℕ→ℝ) (base : ℕ) (v : Fin n→ℂ) (L : List (Fin n)) : Prop where
  data : ∀ (i : ℕ) (hi : i<L.length),readComplex mem base i=v L[i]
  frame : ∀ j,j<base ∨ base+2*L.length≤j → mem j=initial j

def appendWords (mem : ℕ→ℝ) (a : ℕ) (z : ℂ) :=
  Function.update (Function.update mem a z.re) (a+1) z.im

theorem packed_empty {n : ℕ} (s : ℕ→ℝ) (base : ℕ) (v : Fin n→ℂ) : Packed s s base v [] :=
  ⟨by simp,fun _ _=>rfl⟩

theorem packed_append {n base : ℕ} {initial mem : ℕ→ℝ} {v : Fin n→ℂ} {L : List (Fin n)}
    (h : Packed initial mem base v L) (label : Fin n) :
    Packed initial (appendWords mem (base+2*L.length) (v label)) base v (L++[label]) := by
  constructor
  · intro j hj
    by_cases earlier : j<L.length
    · rw [List.getElem_append_left earlier]
      have r : readComplex (appendWords mem (base+2*L.length) (v label)) base j=readComplex mem base j := by
        simp only [readComplex,appendWords,Function.update_of_ne (show base+2*j≠base+2*L.length by omega),
          Function.update_of_ne (show base+2*j≠base+2*L.length+1 by omega),
          Function.update_of_ne (show base+2*j+1≠base+2*L.length by omega),
          Function.update_of_ne (show base+2*j+1≠base+2*L.length+1 by omega)]
      exact r.trans (h.data j earlier)
    · have eq : j=L.length:=by simp at hj;omega
      subst j
      simp [readComplex,appendWords,List.getElem_append_right]
  · intro j hj
    simp only [List.length_append,List.length_singleton] at hj
    have d : j≠base+2*L.length:=by omega
    have e : j≠base+2*L.length+1:=by omega
    simp only [appendWords,Function.update_of_ne d,Function.update_of_ne e]
    exact h.frame j (by omega)

end NLARootAssemblyGridCompact
end
