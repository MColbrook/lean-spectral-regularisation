module

/- Interpreting the computed interval split as a count of enclosed distances.
   The genuine enclosure hypotheses are explicit and are not execution oracles. -/
public import SpectralRegularisation.Implementation.AnnulusScanRootWork

@[expose] public section

noncomputable section
namespace NLAAnnulusScanClient
open DeterministicSpectralRegularisation NLAAnnulusScanCompletion NLAAnnulusInterval
  NLAAnnulusNumerics NLAAnnulusSeparation

def midpoint (m j : ℕ) (eta : ℝ) : ℝ := (inner m j eta+outer m j eta)/2

theorem radii_strict {m j : ℕ} (hm : 2 ≤ m) {eta : ℝ} (he : 0<eta) :
    inner m j eta < midpoint m j eta ∧ midpoint m j eta < outer m j eta := by
  have hp : 1<psi m := one_lt_psi (by omega)
  have hPos : 0 < inner m j eta := by
    dsimp [NLAAnnulusInterval.inner]
    positivity
  have hOuter : outer m j eta=inner m j eta*psi m := by
    dsimp [outer,NLAAnnulusInterval.inner]
    rw [pow_succ]
    ring
  have hGap : inner m j eta < outer m j eta := by rw [hOuter];nlinarith
  dsimp [midpoint]
  constructor <;> linarith

theorem enclosed_distance_split (m left right k j : ℕ) (hm : 2 ≤ m) (eta : ℝ) (he : 0<eta)
    (L U distance : Fin m → ℝ) (initial final : MachineState)
    (h : CompleteRep m left right k j eta L U initial final)
    (hLower : ∀ t, L t ≤ distance t) (hUpper : ∀ t, distance t ≤ U t) :
    ∀ t, distance t < midpoint m j eta ↔ t.val < k := by
  intro t
  obtain ⟨hInner,hOuter⟩ := radii_strict hm he
  constructor
  · intro ht
    by_contra hNot
    have hAfter := h.after t (by omega)
    linarith [hLower t]
  · intro ht
    exact ((hUpper t).trans_lt (h.before t ht)).trans hInner

theorem enclosed_distance_count (m left right k j : ℕ) (hm : 2 ≤ m) (eta : ℝ) (he : 0<eta)
    (L U distance : Fin m → ℝ) (initial final : MachineState)
    (h : CompleteRep m left right k j eta L U initial final)
    (hLower : ∀ t, L t ≤ distance t) (hUpper : ∀ t, distance t ≤ U t) :
    Nonempty ({t : Fin m // distance t < midpoint m j eta} ≃ Fin k) := by
  have hSplit := enclosed_distance_split m left right k j hm eta he L U distance initial final h hLower hUpper
  refine ⟨{
    toFun := fun t => ⟨t.val.val,(hSplit t.val).mp t.property⟩
    invFun := fun i => ⟨⟨i.val,i.isLt.trans_le h.countBound⟩,(hSplit _).mpr i.isLt⟩
    left_inv := ?_
    right_inv := ?_}⟩
  · intro t
    apply Subtype.ext
    exact Fin.ext rfl
  · intro i
    exact Fin.ext rfl

theorem zero_prefix_le_count (m left right k j cut : ℕ) (hm : 2 ≤ m) (eta : ℝ) (he : 0<eta)
    (L U : Fin m → ℝ) (initial final : MachineState)
    (h : CompleteRep m left right k j eta L U initial final) (hCut : cut ≤ m)
    (hZero : ∀ t : Fin m, t.val < cut → L t=0) : cut ≤ k := by
  by_contra hNot
  have hk : k<m := by omega
  have hAfter := h.after ⟨k,hk⟩ le_rfl
  have hL := hZero ⟨k,hk⟩ (by change k<cut;omega)
  have hPositive : 0<outer m j eta := by
    dsimp [outer]
    exact mul_pos (by positivity) (pow_pos (psi_positive (by omega)) _)
  linarith

end NLAAnnulusScanClient
end
