module

public import SpectralRegularisation.Implementation.RootFirstIndividualPencilPairWork

@[expose] public section

/-! Actual returned words and frames. A live coefficient frontier is
published separately from the peak address of dead pair-kernel scratch. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPencil
open DeterministicSpectralRegularisation NLANaturalIndexCode

def returned (kernel : MachineState) : MachineState :=
  scalarRestored {finished kernel with pc:=0}

def PairOutput (n : ℕ) (initial conjugated kernel : MachineState) (ticks : ℕ) : Prop :=
  NLAFFTClientReferenceCauchyPencilPairRoot.Output 32 n 0
    (initial.indices 120004) (arena n (initial.indices 31)) (arena n (initial.indices 31))
    (arena n (initial.indices 31)) (initial.indices 110012) (initial.indices 110013)
    (arena n (initial.indices 31)) ticks {paired conjugated with pc:=0} kernel

theorem finished_saved (s : MachineState) (i : ℕ) (hi : 90000 ≤ i)
    (hout : i < 126150 ∨ 126154 ≤ i) : (finished s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have hn : i∉finishAssignments.map destination := by
    simp [finishAssignments,List.range_succ,destination]
    omega
  exact fun he=>hn (List.mem_map.mpr ⟨a,ha,he.symm⟩)

theorem returned_memory_eq (kernel : MachineState) : (returned kernel).memory=kernel.memory :=
  finished_memory kernel

theorem pair_cache {n t : ℕ} {initial conjugated kernel : MachineState}
    (hc : Conjugated n initial conjugated) (hp : PairOutput n initial conjugated kernel t)
    (i : ℕ) (hi : 126000 ≤ i) (hj : i < 126200) :
    kernel.indices i=(prepared initial).indices i :=
  (hp.frame.indices i (by omega)).trans
    ((paired_frame conjugated i (Or.inr (by omega))).trans (hc.cache i hi hj))

theorem returned_values {n t : ℕ} {initial conjugated kernel : MachineState}
    (hn : initial.indices 0=n) (hc : Conjugated n initial conjugated)
    (hp : PairOutput n initial conjugated kernel t) :
    (returned kernel).indices 0=n ∧
    (returned kernel).indices 1=initial.indices 1 ∧ (returned kernel).indices 2=initial.indices 2 ∧
    (returned kernel).indices 4500=initial.indices 4500 ∧
    (returned kernel).indices 126020=initial.indices 31 ∧
    (returned kernel).indices 126150=coefficientBase n (initial.indices 31) ∧
    (returned kernel).indices 126151=
      NLAFFTClientReferenceCauchyPencilPairProgram.p1Base n (coefficientBase n (initial.indices 31)) ∧
    (returned kernel).indices 126152=
      NLAFFTClientReferenceCauchyPencilPairProgram.qBase n (coefficientBase n (initial.indices 31)) ∧
    (returned kernel).indices 126153=liveEnd n (initial.indices 31) ∧
    (returned kernel).indices 31=liveEnd n (initial.indices 31) := by
  have hCache:=pair_cache hc hp
  have hv:=prepared_values initial
  have hz : kernel.indices 126090=0 := (hCache _ (by decide) (by decide)).trans hv.1
  obtain ⟨hP,hP1,hQ,hS,h0,h1,h2,hBits,h31⟩:=finished_values kernel hz
  refine ⟨h0.trans ((hCache _ (by decide) (by decide)).trans (hv.2.1.trans hn)),
    h1.trans ((hCache _ (by decide) (by decide)).trans hv.2.2.1),
    h2.trans ((hCache _ (by decide) (by decide)).trans hv.2.2.2.1),
    hBits.trans ((hCache _ (by decide) (by decide)).trans hv.2.2.2.2.1),?_,
    hP.trans hp.pPointer,hP1.trans hp.p1Pointer,hQ.trans hp.qPointer,
    hS.trans hp.scratchStart,h31.trans hp.scratchStart⟩
  exact (finished_saved kernel 126020 (by decide) (Or.inl (by decide))).trans
    ((hCache _ (by decide) (by decide)).trans hv.2.2.2.2.2.2.1)

theorem returned_metadata {n t : ℕ} {initial conjugated kernel : MachineState}
    (hc : Conjugated n initial conjugated) (hp : PairOutput n initial conjugated kernel t)
    (i : ℕ) (hi : 15 ≤ i) (hj : i ≤ 35) (h31 : i≠31) :
    (returned kernel).indices i=initial.indices i := by
  have hz : kernel.indices 126090=0 :=
    (pair_cache hc hp 126090 (by decide) (by decide)).trans (prepared_values initial).1
  have he:=finished_metadata kernel i hi hj h31 hz
  have hCache:=pair_cache hc hp (126115+(i-15)) (by omega) (by omega)
  have hSaved:=prepared_metadata initial (i-15) (by omega)
  have hIndex : 15+(i-15)=i:=by omega
  rw [hIndex] at hSaved
  exact he.trans (hCache.trans hSaved)

theorem returned_indices {n t : ℕ} {initial conjugated kernel : MachineState}
    (hc : Conjugated n initial conjugated) (hp : PairOutput n initial conjugated kernel t)
    (i : ℕ) (hi : 90000 ≤ i) (h1 : i < 116060 ∨ 116093 ≤ i)
    (h2 : i < 126000 ∨ 126200 ≤ i) : (returned kernel).indices i=initial.indices i :=
  (finished_frame kernel i hi h2).trans
    ((hp.frame.indices i (by omega)).trans
      ((paired_frame conjugated i (Or.inr (by omega))).trans (hc.indices i hi h1 h2)))

theorem returned_reals {n t : ℕ} {initial conjugated kernel : MachineState}
    (hc : Conjugated n initial conjugated) (hp : PairOutput n initial conjugated kernel t)
    (i : ℕ) (hi : 83 ≤ i) (hout : i < 126000 ∨ 126200 ≤ i) :
    (returned kernel).registers i=initial.registers i :=
  (scalarRestored_frame {finished kernel with pc:=0} i (by omega) (by omega)).trans
    ((congrFun (finished_reals kernel) i).trans
      ((hp.frame.reals i (by omega)).trans
        ((congrFun (paired_reals conjugated) i).trans (hc.reals i hi hout))))

theorem returned_memory {n t : ℕ} {initial conjugated kernel : MachineState}
    (hc : Conjugated n initial conjugated) (hp : PairOutput n initial conjugated kernel t)
    (a : ℕ) (ha : a < initial.indices 31 ∨ peak n (initial.indices 31) ≤ a) :
    (returned kernel).memory a=initial.memory a := by
  rw [returned_memory_eq]
  have hA:=le_max_left (arena n (initial.indices 31))
    (NLAFFTClientReferenceCauchyPencilPairProgram.scratchEnd 32 n 0 (coefficientBase n (initial.indices 31)))
  have hE:=le_max_right (arena n (initial.indices 31))
      (NLAFFTClientReferenceCauchyPencilPairProgram.scratchEnd 32 n 0 (coefficientBase n (initial.indices 31)))
  have hPair : a < arena n (initial.indices 31) ∨
      NLAFFTClientReferenceCauchyPencilPairProgram.scratchEnd 32 n 0
        (coefficientBase n (initial.indices 31)) ≤ a := by
    unfold peak at ha
    unfold arena at ha ⊢
    omega
  have hConj : a < initial.indices 31 ∨ arena n (initial.indices 31) ≤ a := by
    unfold peak at ha
    omega
  exact (hp.frame.memory a hPair).trans
    ((congrFun (paired_memory conjugated) a).trans (hc.memory a hConj))

theorem returned_coefficient {n t : ℕ} {initial conjugated kernel : MachineState}
    (hc : Conjugated n initial conjugated) (hp : PairOutput n initial conjugated kernel t) :
    NLAExponentialWeightCoefficientProgram.coefficientInput (returned kernel)=
      NLAExponentialWeightCoefficientProgram.coefficientInput initial := by
  have h20 : kernel.registers 126020=initial.registers 20 :=
    (hp.frame.reals 126020 (by decide)).trans
      ((congrFun (paired_reals conjugated) 126020).trans hc.scalar_real)
  have h21 : kernel.registers 126021=initial.registers 21 :=
    (hp.frame.reals 126021 (by decide)).trans
      ((congrFun (paired_reals conjugated) 126021).trans hc.scalar_imag)
  have hf:=scalarRestored_values {finished kernel with pc:=0}
  apply Complex.ext
  · exact hf.1.trans ((congrFun (finished_reals kernel) 126020).trans h20)
  · exact hf.2.trans ((congrFun (finished_reals kernel) 126021).trans h21)

end NLARootFirstIndividualPencil
end
