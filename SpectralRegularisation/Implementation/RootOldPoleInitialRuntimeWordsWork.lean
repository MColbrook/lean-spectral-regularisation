module

public import SpectralRegularisation.Implementation.RootOldPoleInitialRuntimeFramesWork
public import SpectralRegularisation.Implementation.RootOldPoleDirectionProductsGeometryWork
public import SpectralRegularisation.Implementation.SeedEigenvectorDirectMeaningWork

@[expose] public section

/-! Attributed existing paired-word, matrix-prefix and vector-prefix proofs
are reused without repeated kernel proof credit. These bridges identify
the same actual retained words throughout the complete allocated runtime. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleInitialRuntimeWords
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
  NLAMatrixMemoryRefinement NLAIndividualMatrixVector NLAVectorProjectionEuclidean
  NLARootOldPoleInitialRuntimeState NLARootOldPoleInitialRuntimePipeline
  NLARootOldPoleInitialRuntimeFrames

variable {q R : ℕ} {initial saved scalar flat core direction outer updated : MachineState}

theorem post_direction_index (h : Pipeline q R initial saved scalar flat core direction outer updated)
    (i : ℕ) (hi : 90000 ≤ i) (h200 : i < 106200 ∨ 106300 ≤ i)
    (h400 : i < 106400 ∨ 106500 ≤ i) : updated.indices i=direction.indices i :=
  (h.update_result.indices i (by omega) h400).trans (h.outer_result.indices i (by omega) h200)

theorem post_core_index (h : Pipeline q R initial saved scalar flat core direction outer updated)
    (i : ℕ) (hi : 90000 ≤ i) (h104 : i < 104000 ∨ 105000 ≤ i)
    (h94 : i≠91094) (h95 : i≠91095) (h96 : i≠91096)
    (h200 : i < 106200 ∨ 106300 ≤ i) (h400 : i < 106400 ∨ 106500 ≤ i) :
    updated.indices i=core.indices i :=
  (post_direction_index h i hi h200 h400).trans
    (h.direction_result.high_indices i hi h104 h94 h95 h96)

theorem source_core_index (h : Pipeline q R initial saved scalar flat core direction outer updated)
    (i : ℕ) (hi : StableIndex i) : core.indices i=initial.indices i := by
  have hk:updated.indices i=core.indices i:=post_core_index h i hi.1 hi.2.1
    (by rcases hi with ⟨h0,h104,h106,h107,h910⟩;omega)
    (by rcases hi with ⟨h0,h104,h106,h107,h910⟩;omega)
    (by rcases hi with ⟨h0,h104,h106,h107,h910⟩;omega)
    (by rcases hi with ⟨h0,h104,h106,h107,h910⟩;omega)
    (by rcases hi with ⟨h0,h104,h106,h107,h910⟩;omega)
  exact hk.symm.trans ((external_frame h).indices i hi)

theorem core_prefix_initial (h : Pipeline q R initial saved scalar flat core direction outer updated)
    (a : ℕ) (ha : a < initial.indices 31) : core.memory a=initial.memory a := by
  have ho:initial.indices 31 ≤ core.indices 31:=h.frontier_order.1.trans
    (h.frontier_order.2.1.trans h.frontier_order.2.2.1)
  exact (post_core_prefix h a (lt_of_lt_of_le ha ho)).symm.trans
    ((external_frame h).memory a (Or.inl ha))

theorem outer_prefix_initial (h : Pipeline q R initial saved scalar flat core direction outer updated)
    (a : ℕ) (ha : a < initial.indices 31) : outer.memory a=initial.memory a := by
  have ho:initial.indices 31 ≤ outer.indices 31:=h.frontier_order.1.trans
    (h.frontier_order.2.1.trans (h.frontier_order.2.2.1.trans
      (h.frontier_order.2.2.2.1.trans h.frontier_order.2.2.2.2.1)))
  exact (post_outer_prefix h a (lt_of_lt_of_le ha ho)).symm.trans
    ((external_frame h).memory a (Or.inl ha))

theorem core_matrix (h : Pipeline q R initial saved scalar flat core direction outer updated)
    (slot : ℕ) (hi : StableIndex slot)
    (hSpan : initial.indices slot+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    readMatrix core.memory (core.indices slot) (initial.indices 0)=
      readMatrix initial.memory (initial.indices slot) (initial.indices 0) := by
  rw [source_core_index h slot hi]
  exact NLASeedEigenvectorDirectMeaning.matrix_prefix _ _ _ initial.memory core.memory hSpan (core_prefix_initial h)

theorem euclidean_prefix (n base frontier : ℕ) (before after : ℕ→ℝ)
    (hSpan : base+2*n ≤ frontier) (hMemory : ∀ a,a < frontier → after a=before a) :
    vector n 1 base after=vector n 1 base before := by
  apply PiLp.ext
  intro j
  have h:=NLARootSeedPrefixTargetData.word_prefix n base frontier before after hSpan hMemory j.val j.is_lt
  simpa only [vector,Nat.one_mul] using h

theorem core_words (h : Pipeline q R initial saved scalar flat core direction outer updated) :
    readComplex updated.memory (updated.indices 106160) 0=(updated.registers 106165:ℂ) := by
  have hPointer:updated.indices 106160=core.indices 106160:=post_core_index h 106160
    (by decide) (by right;decide) (by decide) (by decide) (by decide) (by left;decide) (by left;decide)
  have hSpan:core.indices 106160+2*1 ≤ core.indices 31:=by
    rw [h.core_eq,(NLARootOldPoleCoreScalar.computed_core {flat with pc:=0}).1,
      (NLARootOldPoleCoreScalar.computed_core {flat with pc:=0}).2.1]
  have hWord:=NLARootSeedPrefixTargetData.word_prefix 1 (core.indices 106160) (core.indices 31)
    core.memory updated.memory hSpan (post_core_prefix h) 0 (by decide)
  have hStored:readComplex core.memory (core.indices 106160) 0=(core.registers 106165:ℂ):=by
    rw [h.core_eq,(NLARootOldPoleCoreScalar.computed_core {flat with pc:=0}).2.2.2,
      (NLARootOldPoleCoreScalar.computed_core {flat with pc:=0}).2.2.1]
  rw [hPointer,post_core_real h 106165 (by decide)]
  exact hWord.trans hStored

end NLARootOldPoleInitialRuntimeWords
end
