module

public import SpectralRegularisation.Implementation.RootBatchExactScoreWork
public import SpectralRegularisation.Implementation.RootBatchFirstScoreWordsWork

@[expose] public section

/-! Translate the charged selector's strict natural-label count into a
finite list of distinct current labels. Taking its first m reconstructs
exactly m eligible indices when the batch continues. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate NLAIndividualReferenceSelector
open scoped Classical

def markedLabels {n : ℕ} (est : Fin n→ℝ) (M : ℝ) : List (Fin n) :=
  (List.finRange n).filter (fun i=>decide (4*M<est i))

theorem marked_labels_count {n : ℕ} (a : MachineState) (est : Fin n→ℝ) (M : ℝ)
    (dim : a.indices 0=n) (flag : ∀ i : Fin n,(a.registers 114001^2<score a i.val) ↔ 4*M<est i) :
    badCount a=(markedLabels est M).length := by
  have ident : (List.finRange n).map Fin.val=List.range n:=by
    apply List.ext_getElem
    · simp
    · intro i hi hj;simp
  unfold badCount markedLabels
  rw [dim,←ident,List.filter_map,List.length_map]
  congr 2
  funext i
  simp only [Function.comp_apply,propext (flag i)]

theorem marked_prefix {n : ℕ} (est : Fin n→ℝ) (M : ℝ) (m : ℕ) (enough : m≤(markedLabels est M).length) :
    let out:=(markedLabels est M).take m
    out.length=m ∧ out.Nodup ∧ ∀ i,i∈out → 4*M<est i := by
  dsimp only
  refine ⟨by simp [enough],?_,?_⟩
  · apply List.Nodup.sublist (List.take_sublist ..)
    apply List.Nodup.filter
    exact List.nodup_finRange n
  · intro i hi
    have mem:=List.mem_of_mem_take hi
    exact of_decide_eq_true (List.mem_filter.mp mem).2

end NLARootBatch
end
