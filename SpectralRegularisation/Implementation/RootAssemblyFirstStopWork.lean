module

public import SpectralRegularisation.Implementation.RootAssemblyCutoffIndicesWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionEndpointWork

@[expose] public section

namespace NLARootAssemblyFirstStop

open DeterministicSpectralRegularisation Matrix NLARootLiteralFirstSelection
open NLARootAssemblyCutoffIndices NLARootAssemblyRetainedInput
open NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator BigOperators

def gapWord (s : MachineState) (i : ℕ) : ℝ :=
  (NLAPolynomialDegree.readComplex s.memory (s.indices 114010) i).re

def scoreWord (s : MachineState) (i : ℕ) : ℝ :=
  (NLAPolynomialDegree.readComplex s.memory (s.indices 114011) i).re

/-- The actual score and gap memory words equal the intrinsic projector/gap quantities for every index. -/
theorem stored_score_identity {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program}
    {p : Parameters} {s : MachineState} (h : Result n A δ seed p s) (hn : 2 ≤ n)
    (i : Fin n) :
    gapWord s i = (NLASpectralBounds.nearestGap (nodes n s) i)^2 ∧
    scoreWord s i = (‖basisProjector (matrix n s 120002) (matrix n s 120003) i‖ /
      NLASpectralBounds.nearestGap (nodes n s) i)^2 ∧
    NLAIndividualReferenceSelector.score s i = (‖basisProjector (matrix n s 120002) (matrix n s 120003) i‖ /
      NLASpectralBounds.nearestGap (nodes n s) i)^2 := by
  let l := nodes n s
  let g := NLAIndividualReferenceSelector.gapSq n s.memory (s.indices 120004) i.val
  obtain ⟨gp,⟨j,hji,hit⟩,lower⟩ := NLASpectralBounds.nearestGap_positive_attained_minimum l
    h.reference.injective i (NLASpectralBounds.fin_has_other_index hn i)
  obtain ⟨_,⟨k,hk,hki,hkHit⟩,lo⟩ := NLAIndividualReferenceSelectorGapMath.gapSq_attained n hn s.memory
    (s.indices 120004) i.val i.isLt
  have hjn : j.val ≠ i.val := fun eq => hji (Fin.ext eq)
  have hkn : (⟨k,hk⟩ : Fin n) ≠ i := fun eq => hki (congrArg Fin.val eq)
  have upper : g ≤ (NLASpectralBounds.nearestGap l i)^2 := by
    rw [hit]
    exact (lo j j.isLt hjn).trans_eq (NLAIndividualReferenceSelectorGapMath.distanceSq_eq_norm_sq _ _ _ _)
  have lower' : (NLASpectralBounds.nearestGap l i)^2 ≤ g := by
    change _ ≤ NLAIndividualReferenceSelector.gapSq _ _ _ _
    rw [hkHit,NLAIndividualReferenceSelectorGapMath.distanceSq_eq_norm_sq]
    exact pow_le_pow_left₀ gp.le (lower ⟨k,hk⟩ hkn) 2
  have eg : g=(NLASpectralBounds.nearestGap l i)^2 := le_antisymm upper lower'
  have es : NLAIndividualReferenceSelector.score s i =
      (‖basisProjector (matrix n s 120002) (matrix n s 120003) i‖ / NLASpectralBounds.nearestGap l i)^2 := by
    rw [h.score i,div_pow,basisProjector_square_norm,←eg]
    simp only [columnSquare,rowSquare,Complex.normSq_eq_norm_sq,g]
  refine ⟨?_,?_,es⟩
  · unfold gapWord; rw [(h.selector_words i).1,Complex.ofReal_re]; exact eg
  · unfold scoreWord; rw [(h.selector_words i).2.1,Complex.ofReal_re]; exact es

/-- Consequences of a physical first-decision output for an individual eligible
index. The square root is used only to express the mathematical distance. -/
theorem retained_cutoff {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program}
    {p : Parameters} {s : MachineState} (h : Result n A δ seed p s) (hn : 2 ≤ n)
    (i : Fin n) (hcut : scoreWord s i ≤ (s.registers 114001)^2) :
    let σ := Real.sqrt (gapWord s i)
    let q := s.registers 114001
    0 < σ ∧ σ ≤ 4 ∧ (∀ j : Fin n, i ≠ j → σ ≤ dist (nodes n s i) (nodes n s j)) ∧
      ‖basisProjector (matrix n s 120002) (matrix n s 120003) i‖ ≤ q*σ ∧ 1 ≤ q*σ := by
  intro σ q
  let g := NLAIndividualReferenceSelector.gapSq n s.memory (s.indices 120004) i.val
  let X := matrix n s 120002
  let W := matrix n s 120003
  have hg : gapWord s i = g := by
    unfold gapWord
    rw [(h.selector_words i).1,Complex.ofReal_re]
  have hs : scoreWord s i = NLAIndividualReferenceSelector.score s i := by
    unfold scoreWord
    rw [(h.selector_words i).2.1,Complex.ofReal_re]
  have hgp : 0 < g := h.gap_positive i
  have hσ : 0 < σ := Real.sqrt_pos.mpr (hg ▸ hgp)
  have hσ2 : σ ^ 2 = g := by change (Real.sqrt _)^2 = _; rw [hg,Real.sq_sqrt hgp.le]
  have hq : 0 ≤ q := by
    change 0 ≤ s.registers 114001
    rw [h.threshold]
    have hr := p.radius_positive
    split_ifs <;> dsimp [Qterm,Q,M] <;> positivity
  have hprod : columnSquare n s i * rowSquare n s i = ‖basisProjector X W i‖^2 := by
    rw [basisProjector_square_norm]
    simp only [columnSquare,rowSquare,Complex.normSq_eq_norm_sq,X,W]
  have h2 := hcut
  rw [hs,h.score i,hprod] at h2
  have hle : ‖basisProjector X W i‖^2 ≤ q^2 * g := (div_le_iff₀ hgp).mp h2
  have hproj : ‖basisProjector X W i‖ ≤ q*σ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hq hσ.le)).mp
    rwa [mul_pow,hσ2]
  have hnear := NLAIndividualReferenceSelectorGapMath.gapSq_attained n hn s.memory (s.indices 120004) i.val i.isLt
  have sep (j : Fin n) (hij : i ≠ j) : σ ≤ dist (nodes n s i) (nodes n s j) := by
    have hj : j.val ≠ i.val := fun he => hij (Fin.ext he.symm)
    have hpair := hnear.2.2 j.val j.isLt hj
    rw [NLAIndividualReferenceSelectorGapMath.distanceSq_eq_norm_sq] at hpair
    apply (sq_le_sq₀ hσ.le dist_nonneg).mp
    rw [hσ2,dist_eq_norm]
    exact hpair
  obtain ⟨j,hj,hji,_⟩ := hnear.2.1
  have hij : i ≠ (⟨j,hj⟩ : Fin n) := fun e => hji (congrArg Fin.val e).symm
  have four : σ ≤ 4 := by
    calc σ ≤ dist (nodes n s i) (nodes n s ⟨j,hj⟩) := sep _ hij
         _ ≤ ‖nodes n s i‖ + ‖nodes n s ⟨j,hj⟩‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
         _ ≤ 4 := by linarith [h.reference.node_norm i,h.reference.node_norm ⟨j,hj⟩]
  exact ⟨hσ,four,sep,hproj,(one_le_basisProjector_norm X W h.reference.inverse.2 i).trans hproj⟩

/-- The actual bad-count register gives the exact codimension of all retained
labels, with their original ordering and an independent coordinate completion. -/
theorem selected_basis {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program}
    {p : Parameters} {s : MachineState} (h : Result n A δ seed p s) :
    let q := s.registers 114001
    let S := retained n (NLAIndividualReferenceSelector.score s) q
    S.card + s.indices 114013 = n ∧
      ∃ e : Fin S.card ↪ Fin n, (∀ i j, i < j → e i < e j) ∧
        (∀ k : Fin n, (∃ i, e i=k) ↔ scoreWord s k ≤ q^2) ∧
        ∃ g : Fin n → EuclideanSpace ℂ (Fin n), LinearIndependent ℂ g ∧
          (∀ i : Fin S.card, ∀ hi : i.val < n, g ⟨i.val,hi⟩ = NLARootAssemblyRetainedInput.col (matrix n s 120002) (e i)) ∧
          (∀ j : Fin n, S.card ≤ j.val → ∃ k : Fin n, g j = EuclideanSpace.single k (1:ℂ)) ∧
          ∀ j : Fin n, ∀ hj : j.val < S.card,
            Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (matrix n s 120001) (g j) =
              (nodes n s (e ⟨j.val,hj⟩)) • g j := by
  intro q S
  have hc : S.card + s.indices 114013 = n := by
    rw [h.bad,NLAIndividualReferenceSelector.badCount,h.reference.dimension]
    exact retained_card n _ _
  obtain ⟨e,eo,em⟩ := retained_labels n (NLAIndividualReferenceSelector.score s) q
  have hp : S.card ≤ n := by omega
  obtain ⟨g,hg,hw,ht,he⟩ := retained_eigensystem hp e _ _ _ _ h.reference.inverse.1 h.reference.inverse.2 h.reference.diagonalization
  refine ⟨hc,e,eo,?_,g,hg,fun i _ => hw i,ht,he⟩
  intro k
  unfold scoreWord
  rw [(h.selector_words k).2.1,Complex.ofReal_re]
  exact em k

end NLARootAssemblyFirstStop
