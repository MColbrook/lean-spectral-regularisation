module

public import SpectralRegularisation.Implementation.SeedOriginalSuffixPairWork

@[expose] public section

/-! Opaque internally constructed stage results for the actual fixed suffix.
All retained data and frames follow from the three existing executions. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedOriginalSuffix
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
  NLASeedOriginalSuffixPair

structure Result (q R : ℕ) (initial final : MachineState) : Prop where
  stages : ∃ s inv,NLASeedTriangularSubstitutionAllocated.Result initial s ∧
    NLASeedTriangularInverse.Result q R s inv ∧ NLARootSeedOriginalProductsExecution.Result inv final

theorem Result.pc_transfer {q R : ℕ} {initial final : MachineState} (h : Result q R initial final)
    (inputPC outputPC : ℕ) : Result q R {initial with pc:=inputPC} {final with pc:=outputPC} := by
  obtain ⟨s,inv,hS,hI,hP⟩:=h.stages
  exact ⟨⟨s,inv,hS.pc_transfer inputPC s.pc,hI,hP.pc_transfer inv.pc outputPC⟩⟩

theorem Result.dimension {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    final.indices 0=initial.indices 0 := by
  obtain ⟨s,inv,hS,hI,hP⟩:=h.stages
  exact hP.dimension.trans (NLASeedOriginalSuffixPair.dimension hS hI)

theorem Result.bits {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    final.indices 4500=initial.indices 4500 := by
  obtain ⟨s,inv,hS,hI,hP⟩:=h.stages
  exact hP.bits.trans (hI.bits.trans hS.bits)

theorem Result.metadata {q R : ℕ} {initial final : MachineState} (h : Result q R initial final)
    (i : ℕ) (hi : 15 ≤ i) (hj : i ≤ 35) (h31 : i≠31) : final.indices i=initial.indices i := by
  obtain ⟨s,inv,hS,hI,hP⟩:=h.stages
  exact (hP.metadata i hi hj h31).trans (NLASeedOriginalSuffixPair.metadata hS hI i hi hj h31)

theorem Result.frontier_mono {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    initial.indices 31 ≤ final.indices 31 := by
  obtain ⟨s,inv,hS,hI,hP⟩:=h.stages
  have hm:=NLASeedOriginalSuffixPair.frontier_mono hS hI
  rw [hP.frontier]
  omega

theorem Result.prefix {q R : ℕ} {initial final : MachineState} (h : Result q R initial final)
    (x : ℕ) (hx : x < initial.indices 31) : final.memory x=initial.memory x := by
  obtain ⟨s,inv,hS,hI,hP⟩:=h.stages
  exact (hP.memory_frame x (Or.inl (hx.trans_le (NLASeedOriginalSuffixPair.frontier_mono hS hI)))).trans
    (NLASeedOriginalSuffixPair.prefix_memory hS hI x hx)

theorem Result.high_indices {q R : ℕ} {initial final : MachineState} (h : Result q R initial final)
    (i : ℕ) (hi : 90000 ≤ i) (hj : i < 100000 ∨ 103000 ≤ i)
    (hS' : i≠91082) (hI' : i≠91083) (hX : i≠91084) (hY : i≠91085) (hB : i≠91086) (hFront : i≠91087) :
    final.indices i=initial.indices i := by
  obtain ⟨s,inv,hS,hI,hP⟩:=h.stages
  exact (hP.high_indices i (by omega) (by rcases hj with hj|hj <;> omega) hX hY hB hFront).trans
    (NLASeedOriginalSuffixPair.high_indices hS hI i hi (by rcases hj with hj|hj <;> omega) hS' hI')

theorem Result.real_frame {q R : ℕ} {initial final : MachineState} (h : Result q R initial final)
    (i : ℕ) (hi : 26 ≤ i) : final.registers i=initial.registers i := by
  obtain ⟨s,inv,hS,hI,hP⟩:=h.stages
  exact (hP.real_frame i (by omega)).trans ((hI.real_frame i (by omega)).trans (hS.real_frame i hi))

theorem Result.matrix_prefix {q R : ℕ} {initial final : MachineState} (h : Result q R initial final)
    (base : ℕ) (hSpan : base+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    readMatrix final.memory base (initial.indices 0)=readMatrix initial.memory base (initial.indices 0) :=
  NLASeedEigenvectorDirectMeaning.matrix_prefix _ _ _ _ _ hSpan h.prefix

end NLASeedOriginalSuffix
end
