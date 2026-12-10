module

public import SpectralRegularisation.Implementation.RootFirstIndividualCallCertificateWork

@[expose] public section

/-! The proof of the exact gap/score identity is reused from
NLARootAssemblyFirstStop.stored_score_identity in RootAssemblyFirstStopWork.lean
(AI-authored component, 2026-12-06). This copy uses the original source
modules of the first-iteration program. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualGain
open DeterministicSpectralRegularisation Matrix NLARootLiteralFirstSelection NLARootLocalStagePotential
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


theorem dyadic_window {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program}
    {p : Parameters} {s : MachineState} (h : Result n A δ seed p s) (i : Fin n)
    (hw : 0<NLAIndividualReferenceSelector.weight s i) :
    (2:ℝ)^NLAIndividualReferenceSelector.weight s i ≤
      p.radius*‖basisProjector (matrix n s 120002) (matrix n s 120003) i‖/
        ((2:ℝ)^16*(n:ℝ)*NLASpectralBounds.nearestGap (nodes n s) i) := by
  have hn : 2≤n:=h.parameter_n ▸ p.order
  have active : NLAIndividualReferenceSelector.active s i := by
    by_contra no
    exact (Nat.ne_of_gt hw) (h.inactive i no)
  have cap:=(h.activation i active).2.1
  rw [NLAIndividualReferenceSelector.ratioSq,h.selector_radius,h.reference.dimension,
    (stored_score_identity h hn i).2.2] at cap
  let gap:=NLASpectralBounds.nearestGap (nodes n s) i
  let P:=‖basisProjector (matrix n s 120002) (matrix n s 120003) i‖
  have hg : 0<gap:=(NLASpectralBounds.nearestGap_positive_attained_minimum _ h.reference.injective i
    (NLASpectralBounds.fin_has_other_index hn i)).1
  have hP : 0≤P:=norm_nonneg _
  have hn0 : 0<(n:ℝ):=by exact_mod_cast (by omega : 0<n)
  have hr:=p.radius_positive
  let w:=NLAIndividualReferenceSelector.weight s i.val
  have eq4 : (4:ℝ)^w=((2:ℝ)^w)^2 := by rw [←pow_mul, Nat.mul_comm,pow_mul];norm_num
  have eqR : p.radius^2*(P/gap)^2/((2:ℝ)^32*(n:ℝ)^2) =
      (p.radius*P/((2:ℝ)^16*(n:ℝ)*gap))^2 := by ring
  change (4:ℝ)^w ≤ p.radius^2*(P/gap)^2/((2:ℝ)^32*(n:ℝ)^2) at cap
  rw [eq4,eqR] at cap
  have nonneg : 0≤p.radius*P/((2:ℝ)^16*(n:ℝ)*gap):=by positivity
  change (2:ℝ)^w ≤ p.radius*P/((2:ℝ)^16*(n:ℝ)*gap)
  exact (sq_le_sq₀ (by positivity) nonneg).mp cap

theorem sum_weights (s : MachineState) (n : ℕ) (hd : s.indices 0=n) :
    NLAIndividualReferenceSelector.totalWeight s=∑ i : Fin n,NLAIndividualReferenceSelector.weight s i := by
  rw [Fin.sum_univ_eq_sum_range (NLAIndividualReferenceSelector.weight s)]
  unfold NLAIndividualReferenceSelector.totalWeight
  rw [hd]
  clear hd
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,
      List.sum_cons,List.sum_nil,add_zero,Finset.sum_range_succ]
    simp only [ih]

end NLARootFirstIndividualGain
end
