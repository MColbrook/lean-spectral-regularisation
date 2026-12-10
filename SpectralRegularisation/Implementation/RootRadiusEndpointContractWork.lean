module

/- Full numerical interval promises in the source radius lemma. -/
public import SpectralRegularisation.Implementation.RootRadiusEndpointsWork

@[expose] public section

noncomputable section
namespace NLARootRadiusEndpointContract
open NLARootRadiusNumerics NLARootRadiusEndpoints

def EndpointSpec (m B : ℕ) (r l u : ℝ) : Prop :=
  l ≤ r ∧ r ≤ u ∧
    ((l = 0 ∧ u = (1+relativeRadiusError m)*threshold B) ∨
      (0 < l ∧ u/l ≤ 1+4*relativeRadiusError m)) ∧
    (r < threshold B/(1+relativeRadiusError m) → l = 0)

theorem endpoints_spec (m B : ℕ) (hm : 2 ≤ m) (q r : ℝ) (hr : 0 ≤ r)
    (hCap : q ≤ 64) (hLower : q/(1+relativeRadiusError m) ≤ r)
    (hUpper : r ≤ q*(1+relativeRadiusError m)) :
    EndpointSpec m B r (endpoints m B q).1 (endpoints m B q).2 := by
  obtain ⟨hL,hU⟩ := endpoints_enclose m B hm q r hr hCap hLower hUpper
  refine ⟨hL,hU,?_,?_⟩
  · by_cases h : q ≤ threshold B
    · exact Or.inl (by simp [endpoints,h])
    · exact Or.inr (positive_endpoints_width m B hm q (lt_of_not_ge h) hCap)
  · intro hSmall
    exact congrArg Prod.fst (zero_of_small_true_radius m B hm q r hLower hSmall)

theorem endpoints_zero (m B : ℕ) : endpoints m B 0 = (0,(1+relativeRadiusError m)*threshold B) := by
  have h : (0 : ℝ) ≤ threshold B := by unfold threshold;positivity
  simp [endpoints,h]

theorem zero_endpoint_spec (m B : ℕ) (hm : 2 ≤ m) :
    EndpointSpec m B 0 0 ((1+relativeRadiusError m)*threshold B) := by
  have h := endpoints_spec m B hm 0 0 le_rfl (by norm_num) (by simp) (by simp)
  simpa only [endpoints_zero,Prod.fst,Prod.snd] using h

end NLARootRadiusEndpointContract
end
