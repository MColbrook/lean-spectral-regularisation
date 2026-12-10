module

public import SpectralRegularisation.Implementation.RootInitialCandidateMarshalExecutionWork
public import SpectralRegularisation.Implementation.RootLiteralInitialRootsWork
public import SpectralRegularisation.Implementation.LocalIterationCandidateDataWork

@[expose] public section

/-! Source guards for the actual candidate caller, derived from the
computed initial-root endpoint and its physical spans. No candidate,
root trace, eigensystem, or gain certificate is assumed by Main here. -/
noncomputable section
set_option autoImplicit false
namespace NLARootInitialCandidateInputs
open DeterministicSpectralRegularisation NLARootInitialCandidateMarshal
  NLARootLiteralInitialRoots NLARootInitialReferenceController
  NLAResolventTrueVectors

theorem layout_and_spans (n : ℕ) (s : MachineState) (hn : s.indices 0=n) (h : Spans n s) :
    NLALocalIterationCandidateData.Inputs n 1 1 (s.indices 15) (s.indices 17)
      (s.indices 16) (s.indices 17) (s.indices 96081) (s.indices 19) (s.indices 20)
      (s.indices 31) {published s with pc:=0} ∧
    s.indices 15+2*n ≤ s.indices 31 ∧ s.indices 17+2*n*1 ≤ s.indices 31 ∧
    s.indices 16+2*1*1 ≤ s.indices 31 ∧ s.indices 17+2*n*1 ≤ s.indices 31 ∧
    s.indices 96081+2*n ≤ s.indices 31 ∧ s.indices 19+2*n*n ≤ s.indices 31 ∧
    s.indices 20+2*n*n ≤ s.indices 31 := by
  rcases published_copies s with ⟨hQ,hF,hS,hz,hX,hW,hrank,hlrank⟩
  have h0 : (published s).indices 0=s.indices 0 :=
    published_index_frame s 0 (Or.inl (by decide)) (by decide)
  have h15 : (published s).indices 15=s.indices 15 :=
    published_index_frame s 15 (Or.inl (by decide)) (by decide)
  have h31 : (published s).indices 31=s.indices 31 :=
    published_index_frame s 31 (Or.inl (by decide)) (by decide)
  refine ⟨⟨h0.trans hn,hrank,hlrank,h15,hQ,hF,hS,hz,hX,hW,h31⟩,?_⟩
  rcases h with ⟨hNode,hCore,hFlat,hOldX,hOldW,hB,hQuery⟩
  simpa only [Nat.mul_one,Nat.mul_assoc] using
    And.intro hNode (And.intro hFlat (And.intro hCore (And.intro hFlat
      (And.intro (le_of_eq hQuery) (And.intro hOldX hOldW)))))

theorem injOn_range_of_fin_injective {n : ℕ} (f : ℕ→ℂ)
    (h : Function.Injective (fun i : Fin n=>f i.val)) :
    Set.InjOn f (↑(Finset.range n)) := by
  intro a ha b hb hab
  have ha' : a<n := Finset.mem_range.mp ha
  have hb' : b<n := Finset.mem_range.mp hb
  exact congrArg Fin.val (@h ⟨a,ha'⟩ ⟨b,hb'⟩ hab)

theorem source_guards {n : ℕ} (s : MachineState) (D : SourceData n 1 1)
    (hWords : SourceWords n s D) (hNodes : Function.Injective D.eigenvals)
    (hQueries : Function.Injective (fun i : Fin n=>
      NLAPolynomialDegree.readComplex s.memory (s.indices 96081) i.val))
    (hAway : ∀ i j : Fin n,
      NLAPolynomialDegree.readComplex s.memory (s.indices 96081) i.val ≠ D.eigenvals j) :
    Set.InjOn (NLAPolynomialDegree.readComplex (published s).memory (s.indices 15))
      (↑(Finset.range n)) ∧
    Set.InjOn (NLAPolynomialDegree.readComplex (published s).memory (s.indices 96081))
      (↑(Finset.range n)) ∧
    (∀ i j : Fin n,
      NLAPolynomialDegree.readComplex (published s).memory (s.indices 96081) i.val ≠ 
        NLAPolynomialDegree.readComplex (published s).memory (s.indices 15) j.val) := by
  have hEigen := hWords.2.2.2.1
  have hFin : Function.Injective (fun i : Fin n=>
      NLAPolynomialDegree.readComplex s.memory (s.indices 15) i.val) := by
    intro i j hij
    apply hNodes
    rw [hEigen]
    exact hij
  rw [published_memory]
  refine ⟨injOn_range_of_fin_injective _ hFin,injOn_range_of_fin_injective _ hQueries,?_⟩
  intro i j
  have hNode : D.eigenvals j=NLAPolynomialDegree.readComplex s.memory (s.indices 15) j.val :=
    congrFun hEigen j
  rw [←hNode]
  exact hAway i j

theorem cached_current_matrix {n : ℕ} (s : MachineState) (D : SourceData n 1 1)
    (hWords : SourceWords n s D) :
    NLAMatrixMemoryRefinement.readMatrix (published s).memory ((published s).indices 115021) n=D.B := by
  rw [published_memory,(cache_values s).2 115021 21 (by simp [cacheMap])]
  exact hWords.1.symm

end NLARootInitialCandidateInputs
end
