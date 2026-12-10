module

/- Controlled strong-count fork of ROOT frozen geometric interpretation.
   All original geometry/prefix-count equivalences are attributed reuse;
   only the balanced circle ABI is strengthened to count1, derived from the
   new tail return or retained early-query count.
   Complete geometric interpretation for all branches of a single-centre
   query. Circle counts remain in an actual count/cursor slot; a later common
   array-count loop can normalize that register convention before recovery. -/
public import SpectralRegularisation.Implementation.AnnulusCountNormalizedTailWork
public import SpectralRegularisation.Implementation.AnnulusTriageOutcomeWork
public import SpectralRegularisation.Implementation.AnnulusQueryClassificationWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusCountNormalizedOutcome
open DeterministicSpectralRegularisation NLAAnnulusTriageTail NLAAnnulusCountNormalizedTail NLAAnnulusQueryClassification
  NLARootRadiusEndpointContract NLARootRadiusEndpoints NLAAnnulusInterval NLAAnnulusQueryNumerics

def GeometricOutcome (m B g h : ℕ) (r : Fin m → ℝ) (cap : ℝ) (s : MachineState) : Prop :=
  (s.indices 3=0 ∧ s.indices 4=h+1 ∧
    0 < s.registers 0 ∧ s.registers 0 ≤ s.registers 1 ∧
    s.registers 1 ≤ (1+1/(2:ℝ)^18)*s.registers 0 ∧
    (∀ i : Fin m, g-1 ≤ i.val → i.val ≤ h → s.registers 0 ≤ r i ∧ r i ≤ s.registers 1) ∧
    ∃ f : Fin (h-g+2) → Fin m, Function.Injective f ∧
      ∀ i, s.registers 0 ≤ r (f i) ∧ r (f i) ≤ s.registers 1) ∨
  (∃ k, g ≤ k ∧ k ≤ h ∧ s.indices 3=1 ∧ s.indices 1=k ∧
    0 < s.registers 2 ∧ s.registers 2 < cap ∧
    (∀ i : Fin m, i.val < k → r i ≤ (1-separationFraction m)*s.registers 2) ∧
    (∀ i : Fin m, k ≤ i.val → (1+separationFraction m)*s.registers 2 ≤ r i) ∧
    (∀ i : Fin m, r i < s.registers 2 ↔ i.val < k) ∧
    Nonempty ({i : Fin m // r i < s.registers 2} ≃ Fin k)) ∨
  (∃ k, h < k ∧ k ≤ m ∧ s.indices 3=2 ∧ s.indices 1=k ∧
    0 < s.registers 2 ∧ s.registers 2 < 4*threshold B ∧
    (∀ i : Fin m, r i < s.registers 2 ↔ i.val < k) ∧
    Nonempty ({i : Fin m // r i < s.registers 2} ≃ Fin k) ∧
    ∃ f : Fin k → Fin m, Function.Injective f ∧ ∀ i, r (f i) < 4*threshold B)

theorem array_outcome_to_geometric (m B g h : ℕ) (r : Fin m → ℝ) (cap cap' : ℝ)
    (hCap : cap ≤ cap') (s : MachineState) (hOutcome : ArrayOutcome m g h r cap s)
    (hPhysical : s.indices 1=s.indices 4) :
    GeometricOutcome m B g h r cap' s := by
  rcases hOutcome with hShell|⟨k,hgk,hkh,hFlag,hCount,hPos,hBound,hInner,hOuter,hIff,hEquiv⟩
  · exact Or.inl hShell
  · exact Or.inr (Or.inl ⟨k,hgk,hkh,hFlag,hPhysical.trans hCount,hPos,hBound.trans_le hCap,
      hInner,hOuter,hIff,hEquiv⟩)

theorem balanced_query_outcome (m B g h k j : ℕ) (hm : 2 ≤ m)
    (hgk : g ≤ k) (hkh : k ≤ h) (hkm : k ≤ m) (hjk : j ≤ k)
    (r L U : Fin m → ℝ) (hSpec : ∀ i, EndpointSpec m B (r i) (L i) (U i))
    (hLower : ∀ i : Fin m, i.val < k → U i < inner m j (threshold B))
    (hUpper : ∀ i : Fin m, k ≤ i.val → outer m j (threshold B) < L i)
    (hIff : ∀ i : Fin m, r i < NLAAnnulusScanClient.midpoint m j (threshold B) ↔ i.val < k)
    (s : MachineState) (hFlag : s.indices 3=1) (hCount : s.indices 1=k)
    (hValue : s.registers 2=NLAAnnulusScanClient.midpoint m j (threshold B))
    (cap : ℝ) (hCap : 4*threshold B ≤ cap) : GeometricOutcome m B g h r cap s := by
  obtain ⟨hPos,hBound,hInner,hOuter,hSmall⟩ :=
    query_margins_and_cluster m B k j hm hjk hkm r L U hSpec hLower hUpper
  have hSplit : ∀ i : Fin m, r i < s.registers 2 ↔ i.val < k := by simpa only [hValue] using hIff
  refine Or.inr (Or.inl ⟨k,hgk,hkh,hFlag,hCount,?_,?_,?_,?_,hSplit,
    NLAAnnulusGapCircleClient.prefix_count_equiv m k hkm r (s.registers 2) hSplit⟩)
  · simpa only [hValue] using hPos
  · simpa only [hValue] using hBound.trans_le hCap
  · simpa only [hValue] using hInner
  · simpa only [hValue] using hOuter

theorem large_query_outcome (m B g h k j : ℕ) (hm : 2 ≤ m)
    (hhk : h < k) (hkm : k ≤ m) (hjk : j ≤ k)
    (r L U : Fin m → ℝ) (hSpec : ∀ i, EndpointSpec m B (r i) (L i) (U i))
    (hLower : ∀ i : Fin m, i.val < k → U i < inner m j (threshold B))
    (hUpper : ∀ i : Fin m, k ≤ i.val → outer m j (threshold B) < L i)
    (hIff : ∀ i : Fin m, r i < NLAAnnulusScanClient.midpoint m j (threshold B) ↔ i.val < k)
    (s : MachineState) (hFlag : s.indices 3=2) (hCount : s.indices 1=k)
    (hValue : s.registers 2=NLAAnnulusScanClient.midpoint m j (threshold B)) (cap : ℝ) :
    GeometricOutcome m B g h r cap s := by
  obtain ⟨hPos,hBound,hInner,hOuter,hSmall⟩ :=
    query_margins_and_cluster m B k j hm hjk hkm r L U hSpec hLower hUpper
  have hSplit : ∀ i : Fin m, r i < s.registers 2 ↔ i.val < k := by simpa only [hValue] using hIff
  refine Or.inr (Or.inr ⟨k,hhk,hkm,hFlag,hCount,?_,?_,hSplit,
    NLAAnnulusGapCircleClient.prefix_count_equiv m k hkm r (s.registers 2) hSplit,
    query_cluster_embedding m B k hkm r hSmall⟩)
  · simpa only [hValue] using hPos
  · simpa only [hValue] using hBound


theorem forget_count (m B g h : ℕ) (r : Fin m→ℝ) (cap : ℝ) (s : MachineState)
    (hOutcome : GeometricOutcome m B g h r cap s) :
    NLAAnnulusTriageOutcome.GeometricOutcome m B g h r cap s := by
  rcases hOutcome with hShell|hCircle|hCluster
  · exact Or.inl hShell
  · rcases hCircle with ⟨k,hgk,hkh,hFlag,hCount,hPos,hBound,hInner,hOuter,hIff,hEquiv⟩
    exact Or.inr (Or.inl ⟨k,hgk,hkh,hFlag,Or.inl hCount,hPos,hBound,hInner,hOuter,hIff,hEquiv⟩)
  · exact Or.inr (Or.inr hCluster)

end NLAAnnulusCountNormalizedOutcome
end
