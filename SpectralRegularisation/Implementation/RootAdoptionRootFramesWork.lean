module

public import SpectralRegularisation.Implementation.RootAdoptionMatchedSourceWork
public import SpectralRegularisation.Implementation.RootInitialRootFramesWork
public import SpectralRegularisation.Implementation.RootInitialRootHighFramesWork

@[expose] public section

/-! Transport the actual initial reference through the doubled-precision implicit root
program. This uses only its recorded prefix, metadata and REAL frames.
The published live frontier is not asserted to be past all dead writes. -/
noncomputable section
set_option autoImplicit false
namespace NLARootAdoptionRootFrames
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLALocalIterationStoredReference NLALocalIterationRootGeometry
  NLARootInitialReferenceController NLAResolventTrueVectors

-- Proof elaboration uses the generic run equations instead of expanding
-- the thirteen closed arithmetic assignments. No resource cap is changed.
attribute [local irreducible] NLANaturalIndexCode.run

theorem prepared_index (s : MachineState) (i : ℕ) (hi : i<98000) (h4500 : i≠4500) :
    (NLARootAdoptionPrecisionProgram.prepared {s with pc:=0}).indices i=s.indices i := by
  exact (NLARootAdoptionPrecisionProgram.double_index_frame
    (NLALocalIterationImplicitReference.prepared {s with pc:=0}) i h4500).trans
      (NLARootInitialRootFrames.prepared_index s i hi h4500)

theorem prepared_data (s : MachineState) :
    (NLARootAdoptionPrecisionProgram.prepared {s with pc:=0}).memory=s.memory ∧
      (NLARootAdoptionPrecisionProgram.prepared {s with pc:=0}).registers=s.registers := by
  constructor
  · exact NLARootAdoptionPrecisionProgram.prepared_memory {s with pc:=0}
  · exact (NLARootInitialRootFrames.prepared_data s).2

theorem memory_prefix {s out : MachineState}
    (h : NLALocalIterationImplicitReference.Result (NLARootAdoptionPrecisionProgram.prepared {s with pc:=0}) out)
    (a : ℕ) (ha : a<s.indices 31) : out.memory a=s.memory a := by
  have hFront : NLALocalIterationStoredReference.frontier (NLARootAdoptionPrecisionProgram.prepared {s with pc:=0})=s.indices 31 :=
    prepared_index s 31 (by decide) (by decide)
  have hx : a<NLALocalIterationStoredReference.frontier (NLARootAdoptionPrecisionProgram.prepared {s with pc:=0}) := by rw [hFront];exact ha
  exact (h.memory_prefix a hx).trans (congrFun (prepared_data s).1 a)

theorem metadata {s out : MachineState}
    (h : NLALocalIterationImplicitReference.Result (NLARootAdoptionPrecisionProgram.prepared {s with pc:=0}) out)
    (i : ℕ) (hi : 15 ≤ i) (hj : i ≤ 30) : out.indices i=s.indices i :=
  (h.metadata i hi hj).trans (prepared_index s i (by omega) (by omega))

theorem frontier_le {s out : MachineState}
    (h : NLALocalIterationImplicitReference.Result (NLARootAdoptionPrecisionProgram.prepared {s with pc:=0}) out) :
    s.indices 31 ≤ out.indices 31 := by
  rw [h.frontier,h.nodes_pointer]
  change s.indices 31 ≤ NLALocalIterationCharpolyRootProgram.rootArena
    (NLARootAdoptionPrecisionProgram.prepared {s with pc:=0})+
      2*order (NLARootAdoptionPrecisionProgram.prepared {s with pc:=0})
  unfold NLALocalIterationCharpolyRootProgram.rootArena NLARootCirclePreparationProgram.workspaceEnd
  unfold order NLALocalIterationStoredReference.frontier
  rw [prepared_index s 0 (by decide) (by decide),prepared_index s 31 (by decide) (by decide)]
  omega

theorem source_words {n : ℕ} {s out : MachineState} (hDimension : s.indices 0=n)
    (hWidth : s.indices 1=1) (hGeometry : Geometry s) (D : SourceData n 1 1)
    (hWords : SourceWords n s D)
    (h : NLALocalIterationImplicitReference.Result (NLARootAdoptionPrecisionProgram.prepared {s with pc:=0}) out) :
    SourceWords n out D ∧ out.indices 0=n ∧ out.indices 1=1 ∧ s.indices 31 ≤ out.indices 31 := by
  subst n
  rcases hWords with ⟨hB,hX,hW,hNodes,hQ,hS,hFPhysical,hF,hH,hRefGap⟩
  have hNodeSpan : s.indices 15+2*s.indices 0 ≤ s.indices 31 := by
    simpa only [order,NLALocalIterationStoredReference.frontier] using hGeometry.nodes_before
  have hCoreSpan : s.indices 16+2 ≤ s.indices 31 := by
    simpa only [order,NLALocalIterationStoredReference.frontier,width,hWidth,mul_one] using hGeometry.core_before
  have hFlatSpan : s.indices 17+2*s.indices 0 ≤ s.indices 31 := by
    simpa only [order,NLALocalIterationStoredReference.frontier,width,hWidth,mul_one] using hGeometry.left_before
  have hXSpan : s.indices 19+2*(s.indices 0*s.indices 0) ≤ s.indices 31 := by
    simpa only [order,NLALocalIterationStoredReference.frontier,Nat.mul_assoc] using hGeometry.x_before
  have hWSpan : s.indices 20+2*(s.indices 0*s.indices 0) ≤ s.indices 31 := by
    simpa only [order,NLALocalIterationStoredReference.frontier,Nat.mul_assoc] using hGeometry.w_before
  have hBSpan : s.indices 21+2*(s.indices 0*s.indices 0) ≤ s.indices 31 := by
    simpa only [order,NLALocalIterationStoredReference.frontier,Nat.mul_assoc] using hGeometry.b_before
  have hMatrix (base : ℕ) (hSpan : base+2*(s.indices 0*s.indices 0) ≤ s.indices 31) :
      NLAMatrixMemoryRefinement.readMatrix out.memory base (s.indices 0)=
        NLAMatrixMemoryRefinement.readMatrix s.memory base (s.indices 0) :=
    NLASeedEigenvectorDirectMeaning.matrix_prefix _ _ _ s.memory out.memory hSpan
      (fun a ha=>memory_prefix h a ha)
  have hVector (base : ℕ) (hSpan : base+2*s.indices 0 ≤ s.indices 31) :
      NLAIndividualMatrixVector.readVector (s.indices 0) out.memory base=
        NLAIndividualMatrixVector.readVector (s.indices 0) s.memory base := by
    funext i
    exact NLARootSeedPrefixTargetData.word_prefix _ _ _ s.memory out.memory hSpan
      (fun a ha=>memory_prefix h a ha) i.val i.isLt
  have hSmall : NLAFFTClientReferenceCauchyPencilCharpolyValues.smallMatrix 1 (s.indices 16) out.memory=
      NLAFFTClientReferenceCauchyPencilCharpolyValues.smallMatrix 1 (s.indices 16) s.memory := by
    ext i j
    have hi : i.val=0 := by omega
    have hj : j.val=0 := by omega
    change NLAPolynomialDegree.readComplex out.memory (s.indices 16) (i.val*1+j.val)=
      NLAPolynomialDegree.readComplex s.memory (s.indices 16) (i.val*1+j.val)
    have hw:=NLARootSeedPrefixTargetData.word_prefix 1 (s.indices 16) (s.indices 31)
      s.memory out.memory hCoreSpan (fun a ha=>memory_prefix h a ha) 0 (by decide)
    simpa only [hi,hj,zero_mul,zero_add] using hw
  have hCoreReal : out.registers 106165=s.registers 106165 :=
    (h.real_frame 106165 (by decide) (by decide)).trans (congrFun (prepared_data s).2 106165)
  have hDeltaReal : out.registers 90000=s.registers 90000 :=
    (h.real_frame 90000 (by decide) (by decide)).trans (congrFun (prepared_data s).2 90000)
  have hLevel : out.indices 91010=s.indices 91010 :=
    (h.index_frame 91010 (by decide) (by decide) (by decide) (by decide)).trans
      (prepared_index s 91010 (by decide) (by decide))
  refine ⟨?_,?_,?_,frontier_le h⟩
  · unfold SourceWords
    rw [metadata h 21 (by decide) (by decide),metadata h 19 (by decide) (by decide),
      metadata h 20 (by decide) (by decide),metadata h 15 (by decide) (by decide),
      metadata h 17 (by decide) (by decide),metadata h 16 (by decide) (by decide),hCoreReal]
    refine ⟨hB.trans (hMatrix _ hBSpan).symm,hX.trans (hMatrix _ hXSpan).symm,
      hW.trans (hMatrix _ hWSpan).symm,hNodes.trans (hVector _ hNodeSpan).symm,?_,?_,
      hFPhysical.trans hSmall.symm,hF,?_,?_⟩
    · rw [hVector _ hFlatSpan];exact hQ
    · rw [hVector _ hFlatSpan];exact hS
    · have he : NLARootOldPoleSeedFacts.paperH (s.indices 0) out=
          NLARootOldPoleSeedFacts.paperH (s.indices 0) s := by
        unfold NLARootOldPoleSeedFacts.paperH
        rw [hLevel]
      rw [he];exact hH
    · rw [hDeltaReal];exact hRefGap
  · exact h.dimension.trans (prepared_index s 0 (by decide) (by decide))
  · exact h.width.trans ((prepared_index s 1 (by decide) (by decide)).trans hWidth)

theorem source_spans {n : ℕ} {s out : MachineState} (hDimension : s.indices 0=n)
    (hWidth : s.indices 1=1) (hGeometry : Geometry s)
    (h : NLALocalIterationImplicitReference.Result (NLARootAdoptionPrecisionProgram.prepared {s with pc:=0}) out) :
    out.indices 15+2*n ≤ out.indices 31 ∧ out.indices 16+2 ≤ out.indices 31 ∧
      out.indices 17+2*n ≤ out.indices 31 ∧
      out.indices 19+2*(n*n) ≤ out.indices 31 ∧
      out.indices 20+2*(n*n) ≤ out.indices 31 ∧
      out.indices 21+2*(n*n) ≤ out.indices 31 ∧
      out.indices 96081+2*n=out.indices 31 := by
  subst n
  have hFront:=frontier_le h
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [metadata h 15 (by decide) (by decide)]
    exact le_trans (by simpa only [order,NLALocalIterationStoredReference.frontier] using hGeometry.nodes_before) hFront
  · rw [metadata h 16 (by decide) (by decide)]
    exact le_trans (by simpa only [order,NLALocalIterationStoredReference.frontier,width,hWidth,mul_one] using hGeometry.core_before) hFront
  · rw [metadata h 17 (by decide) (by decide)]
    exact le_trans (by simpa only [order,NLALocalIterationStoredReference.frontier,width,hWidth,mul_one] using hGeometry.left_before) hFront
  · rw [metadata h 19 (by decide) (by decide)]
    exact le_trans (by simpa only [order,NLALocalIterationStoredReference.frontier,Nat.mul_assoc] using hGeometry.x_before) hFront
  · rw [metadata h 20 (by decide) (by decide)]
    exact le_trans (by simpa only [order,NLALocalIterationStoredReference.frontier,Nat.mul_assoc] using hGeometry.w_before) hFront
  · rw [metadata h 21 (by decide) (by decide)]
    exact le_trans (by simpa only [order,NLALocalIterationStoredReference.frontier,Nat.mul_assoc] using hGeometry.b_before) hFront
  · simpa only [order,prepared_index s 0 (by decide) (by decide)] using h.frontier.symm

theorem prepared_high_index (s : MachineState) (i : ℕ) (hi : 98012 ≤ i) :
    (NLARootAdoptionPrecisionProgram.prepared {s with pc:=0}).indices i=s.indices i := by
  exact (NLARootAdoptionPrecisionProgram.double_index_frame
    (NLALocalIterationImplicitReference.prepared {s with pc:=0}) i (by omega)).trans
      (NLARootInitialRootHighFrames.prepared_high_index s i hi)

theorem high_indices {s out : MachineState}
    (h : NLALocalIterationImplicitReference.Result (NLARootAdoptionPrecisionProgram.prepared {s with pc:=0}) out)
    (i : ℕ) (hi : 98012 ≤ i) : out.indices i=s.indices i :=
  (h.index_frame i (by omega) (by omega) (Or.inr (by omega)) (Or.inr (by omega))).trans
    (prepared_high_index s i hi)

theorem reals {s out : MachineState}
    (h : NLALocalIterationImplicitReference.Result (NLARootAdoptionPrecisionProgram.prepared {s with pc:=0}) out)
    (i : ℕ) (hi : 6200 ≤ i) (hne : i≠97089) : out.registers i=s.registers i :=
  (h.real_frame i hi hne).trans (congrFun (prepared_data s).2 i)

end NLARootAdoptionRootFrames
end
