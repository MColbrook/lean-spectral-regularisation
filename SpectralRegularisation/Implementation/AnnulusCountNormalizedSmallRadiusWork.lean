module

public import SpectralRegularisation.Implementation.AnnulusCountNormalizedProgressCallerWork
public import SpectralRegularisation.Implementation.RootOccurrenceAlignmentWork

@[expose] public section

/-! Small-radius progress uses both the actual query's positive-lower path
fact and its EndpointSpec. GeometricOutcome alone is intentionally insufficient.
Occurrences are transported across independent root orderings, with repetitions. -/
noncomputable section
set_option autoImplicit false
namespace NLAAnnulusCountNormalizedSmallRadius
open Polynomial DeterministicSpectralRegularisation NLAAnnulusTargetCounts
  NLARootRadiusEndpointContract NLARootRadiusEndpoints NLARootRadiusNumerics
open scoped BigOperators

theorem ordered_prefix_of_card {m g : ℕ} (hg : 1≤g) (hgm : g≤m)
    (r : Fin m→ℝ) (hOrder : Monotone r) (R : ℝ)
    (hCard : g≤Nat.card {i : Fin m // r i≤R}) :
    r ⟨g-1,by omega⟩≤R := by
  classical
  by_contra h
  have hStrict : R<r ⟨g-1,by omega⟩ := lt_of_not_ge h
  let S := {i : Fin m // r i≤R}
  letI : Fintype S := Fintype.ofFinite S
  have hBefore (i : S) : i.val.val<g-1 := by
    by_contra hn
    have hLe : (⟨g-1,by omega⟩ : Fin m) ≤ i.val := by
      exact Nat.le_of_not_gt hn
    exact (not_le_of_gt hStrict) ((hOrder hLe).trans i.property)
  let f : S→Fin (g-1) := fun i=>⟨i.val.val,hBefore i⟩
  have hInj : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    apply Fin.ext
    have hn := congrArg (fun z : Fin (g-1) => z.val) he
    exact hn
  have hBound : Nat.card S≤g-1 := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using
      Fintype.card_le_of_injective f hInj
  change Nat.card {i : Fin m // r i≤R}≤g-1 at hBound
  omega

theorem large_mass_ge_target (m n : ℕ) (hm : 200<m) (hMass : 22*m≤25*n) :
    targetLower m≤n := by
  rw [(large_targets m hm).1]
  unfold NLARootSplitNumerics.lowerCount
  omega

theorem half_threshold_lt_cutoff (m B : ℕ) (hm : 2≤m) :
    threshold B/2<threshold B/(1+relativeRadiusError m) := by
  obtain ⟨hPos,hSmall⟩:=relative_error_positive_small hm
  have hEta : 0<threshold B := by unfold threshold;positivity
  apply (lt_div_iff₀ (by positivity : 0<1+relativeRadiusError m)).mpr
  nlinarith

theorem mass_forces_positive_tag {m B left right : ℕ} (hm : 200<m)
    (roots : Fin m→ℂ) (Y : ℂ) (r : ℝ) (s : MachineState)
    (hOrder : Monotone (fun i=>‖roots i-Y‖))
    (hSpec : ∀ i, EndpointSpec m B ‖roots i-Y‖
      (s.memory (left+i.val)) (s.memory (right+i.val)))
    (hPath : s.indices 3=0 → 0<s.memory (left+(targetLower m-1)))
    (hMass : 22*m≤25*Nat.card {i : Fin m // ‖roots i-Y‖≤r/100})
    (hSmall : r≤50*threshold B) : s.indices 3≠0 := by
  have hm2 : 2≤m := by omega
  obtain ⟨hg,hgh,hhm,_⟩:=targets_balanced m hm2
  have hPrefix:=ordered_prefix_of_card hg (by omega)
    (fun i=>‖roots i-Y‖) hOrder (r/100) (large_mass_ge_target m _ hm hMass)
  let i : Fin m := ⟨targetLower m-1,by omega⟩
  have hDistance : ‖roots i-Y‖<threshold B/(1+relativeRadiusError m) := by
    have hCut:=half_threshold_lt_cutoff m B hm2
    change ‖roots ⟨targetLower m-1,by omega⟩-Y‖<_
    linarith
  have hZero : s.memory (left+(targetLower m-1))=0 := (hSpec i).2.2.2 hDistance
  intro hTag
  have hPositive:=hPath hTag
  linarith

theorem transported_mass_forces_positive_tag {m B left right : ℕ} (hm : 200<m)
    (p : ℂ[X]) (a roots : Fin m→ℂ)
    (ha : p=∏ i,(X-C (a i))) (hRoots : p=∏ i,(X-C (roots i)))
    (Y : ℂ) (r : ℝ) (s : MachineState)
    (hOrder : Monotone (fun i=>‖roots i-Y‖))
    (hSpec : ∀ i, EndpointSpec m B ‖roots i-Y‖
      (s.memory (left+i.val)) (s.memory (right+i.val)))
    (hPath : s.indices 3=0 → 0<s.memory (left+(targetLower m-1)))
    (hMass : 22*m≤25*Nat.card {i : Fin m // ‖a i-Y‖≤r/100})
    (hSmall : r≤50*threshold B) : s.indices 3≠0 := by
  have hCard:=NLARootOccurrenceAlignment.root_predicate_card_eq p a roots ha hRoots
    (fun z=>‖z-Y‖≤r/100)
  apply mass_forces_positive_tag hm roots Y r s hOrder hSpec hPath
    (by simpa only [hCard] using hMass) hSmall

end NLAAnnulusCountNormalizedSmallRadius
end
