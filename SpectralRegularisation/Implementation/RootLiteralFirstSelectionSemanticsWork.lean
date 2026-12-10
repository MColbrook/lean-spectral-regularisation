module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionDataWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorSourceTransportWork

@[expose] public section

/-! Transport exact selector meanings only over bounded, protected source
arrays. This reuses the reviewed nearest-gap source transport. No equality
of unbounded heaps or of out-of-range node functions is inferred. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralFirstSelection
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAIndividualReferenceSelector

structure SelectorMeaning (old new : MachineState) : Prop where
  score : ∀ i : ℕ,i<old.indices 0 → NLAIndividualReferenceSelector.score new i=NLAIndividualReferenceSelector.score old i
  ratio : ∀ i : ℕ,i<old.indices 0 → ratioSq new i=ratioSq old i
  active : ∀ i : ℕ,i<old.indices 0 → (NLAIndividualReferenceSelector.active new i ↔ NLAIndividualReferenceSelector.active old i)
  weight : ∀ i : ℕ,i<old.indices 0 → NLAIndividualReferenceSelector.weight new i=NLAIndividualReferenceSelector.weight old i
  bad : badCount new=badCount old
  total : totalWeight new=totalWeight old
  depth : depth new=depth old

theorem list_map_values {α : Type} (f g : ℕ→α) (l : List ℕ)
    (h : ∀ i : ℕ,i∈l → f i=g i) : l.map f=l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,h a (by simp)]
    rw [ih (fun i hi=>h i (by simp [hi]))]

theorem list_filter_values (f g : ℕ→Bool) (l : List ℕ)
    (h : ∀ i : ℕ,i∈l → f i=g i) : l.filter f=l.filter g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons,h a (by simp),ih (fun i hi=>h i (by simp [hi]))]

theorem list_fold_max_values (f g : ℕ→ℝ) (l : List ℕ)
    (h : ∀ i : ℕ,i∈l → f i=g i) (start : ℝ) :
    l.foldl (fun b i=>max b (f i)) start=l.foldl (fun b i=>max b (g i)) start := by
  induction l generalizing start with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons,h a (by simp)]
    exact ih (fun i hi=>h i (by simp [hi])) _

theorem selector_meaning_transfer {old new : MachineState}
    (hn : 2 ≤ old.indices 0)
    (hs : NLAIndividualReferenceSelectorFrontData.SourcesBefore old)
    (hi : ∀ i : ℕ,i∈[0,114001,114002,114003] → new.indices i=old.indices i)
    (hr : new.registers 114000=old.registers 114000)
    (hq : new.registers 114001=old.registers 114001)
    (hm : ∀ a : ℕ,a<old.indices 31 → new.memory a=old.memory a) :
    SelectorMeaning old new := by
  have h0:=hi 0 (by decide)
  have hN:=hi 114001 (by decide)
  have hA:=hi 114002 (by decide)
  have hB:=hi 114003 (by decide)
  have hG (i : ℕ) (hI : i<old.indices 0) :
      gapSq (new.indices 0) new.memory (new.indices 114001) i=
        gapSq (old.indices 0) old.memory (old.indices 114001) i := by
    rw [h0,hN]
    apply NLAIndividualReferenceSelectorSourceTransport.gapSq_transport _ _ _ _ _ hn hI
    intro j hj
    exact NLAIndividualReferenceSelectorSourceTransport.readComplex_prefix _ _ _ _ _ hm
      (by have:=hs.nodes;omega)
  have hS (i : ℕ) (hI : i<old.indices 0) :
      NLAIndividualReferenceSelector.score new i=NLAIndividualReferenceSelector.score old i := by
    simp only [NLAIndividualReferenceSelector.score,hG i hI,hA,hB]
    rw [hm _ (by have:=hs.alpha;omega),hm _ (by have:=hs.beta;omega)]
  have hR (i : ℕ) (hI : i<old.indices 0) : ratioSq new i=ratioSq old i := by
    simp only [ratioSq,hr,h0,hS i hI]
  have hAct (i : ℕ) (hI : i<old.indices 0) :
      NLAIndividualReferenceSelector.active new i ↔ NLAIndividualReferenceSelector.active old i := by
    simp only [NLAIndividualReferenceSelector.active,h0,hr,hS i hI]
  have hW (i : ℕ) (hI : i<old.indices 0) :
      NLAIndividualReferenceSelector.weight new i=NLAIndividualReferenceSelector.weight old i := by
    by_cases ha : NLAIndividualReferenceSelector.active old i
    · simp only [NLAIndividualReferenceSelector.weight,if_pos ha,
        if_pos ((hAct i hI).mpr ha),hR i hI]
    · have hb : ¬NLAIndividualReferenceSelector.active new i := fun h=>(ha ((hAct i hI).mp h))
      simp only [NLAIndividualReferenceSelector.weight,if_neg ha,if_neg hb]
  refine ⟨hS,hR,hAct,hW,?_,?_,?_⟩
  · unfold badCount
    rw [h0]
    congr 1
    apply list_filter_values
    intro i hi
    simp only [hq,hS i (List.mem_range.mp hi)]
  · unfold totalWeight
    rw [h0]
    congr 1
    exact list_map_values _ _ _ (fun i hi=>hW i (List.mem_range.mp hi))
  · unfold depth
    congr 1
    congr 1
    unfold maxRatio
    rw [h0]
    exact list_fold_max_values _ _ _ (fun i hi=>hR i (List.mem_range.mp hi)) 1

end NLARootLiteralFirstSelection
end
