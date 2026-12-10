module

/- Attributed source port of PolynomialTallSkinnyPreludeWork; original pinned source SHA256 13a7640a37cf53d840ca12cc9cc730e1f06d8c2c5164bbb91929207a27e91a8b. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyZeroWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialTallSkinnyCoverWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialTallSkinnyPrelude
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialTallSkinnyProgram NLAFFTClientPolynomialTallSkinnyData
open NLAFFTClientPolynomialTallSkinnyControl NLAFFTClientPolynomialTallSkinnyReady
open NLAFFTClientPolynomialTallSkinnyZero NLAFFTClientPolynomialTallSkinnyCover
variable {q R : ℕ}

theorem prelude_execute (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (L : Layout) (s : MachineState) (hpc : s.pc=0) (hi : Inputs L s) (hw : 0 < L.order) :
    ∃ ticks t, execute (tallSkinnyProgram K scheme) ticks s=some t ∧
      t.pc=address K scheme 9 ∧
      ticks ≤ 8*outputCount L+3*NLAThinProductBlocking.blockCount L.rows L.order+
        3*NLAThinProductBlocking.blockCount L.inner L.order+59 ∧
      Counted L t ∧ t.indices 15100=0 ∧ t.indices 15101=0 ∧
      (∀ z < outputWords L, t.memory (L.output+z)=0) ∧
      (∀ z, z < L.output ∨ outputEnd L ≤ z → t.memory z=s.memory z) ∧
      (∀ i, 15200 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ready,hs,hpr,hcr,hsm,hsr,hsi⟩:=setup_execute K scheme L s hpc hi
  obtain ⟨tz,z,hz,hpz,htz,hcz,hZero,hzm,hzi,hzr⟩:=zero_execute K scheme L ready hpr hcr
  obtain ⟨r,hR,hprR,hcR,hRows,hrm,hrr,hri⟩:=cover_execute true K scheme L z hw hpz hcz
  have hKeepsRow : ∀ a∈saveRowAssignments, ¬paramSlot (destination a) := by
    simp [saveRowAssignments,destination,paramSlot]
  have hWritesRow : ∀ a∈saveRowAssignments, destination a < 15200 := by
    simp [saveRowAssignments,destination]
  obtain ⟨saved,hRS,hpS,hcS,hrsm,hrsr,hridx,hrsi⟩:=settings_execute K scheme L saveRowAssignments
    5 6 (by decide) rfl hKeepsRow hWritesRow r hprR hcR
  have hSavedRows : saved.indices 15026=NLAThinProductBlocking.blockCount L.rows L.order := by
    simp [hridx,saveRowAssignments,run,applyAssignment,destination,value,hRows,hcR.zero_eq]
  obtain ⟨g,hG,hpg,hcg,hInner,hgm,hgr,hgi⟩:=cover_execute false K scheme L saved hw hpS hcS
  have hKeepsInner : ∀ a∈saveInnerAssignments, ¬paramSlot (destination a) := by
    simp [saveInnerAssignments,destination,paramSlot]
  have hWritesInner : ∀ a∈saveInnerAssignments, destination a < 15200 := by
    simp [saveInnerAssignments,destination]
  obtain ⟨t,hIS,hpt,hct,hism,hisr,hiidx,hisi⟩:=settings_execute K scheme L saveInnerAssignments
    8 9 (by decide) rfl hKeepsInner hWritesInner g hpg hcg
  have hFinalRows : t.indices 15026=NLAThinProductBlocking.blockCount L.rows L.order := by
    have hKeep:=hgi 15026 (by omega)
    simpa [hiidx,saveInnerAssignments,run,applyAssignment,destination,value] using hKeep.trans hSavedRows
  have hFinalInner : t.indices 15027=NLAThinProductBlocking.blockCount L.inner L.order := by
    simp [hiidx,saveInnerAssignments,run,applyAssignment,destination,value,hInner,hcg.zero_eq]
  have hOuter : t.indices 15100=0 ∧ t.indices 15101=0 := by
    simp [hiidx,saveInnerAssignments,run,applyAssignment,destination,value]
  have hRS2 : execute (tallSkinnyProgram K scheme) 2 r=some saved := by
    simpa [saveRowAssignments] using hRS
  have hIS4 : execute (tallSkinnyProgram K scheme) 4 g=some t := by
    simpa [saveInnerAssignments] using hIS
  have hRplain : execute (tallSkinnyProgram K scheme)
      (3*NLAThinProductBlocking.blockCount L.rows L.order+8) z=some r := by simpa using hR
  have hGplain : execute (tallSkinnyProgram K scheme)
      (3*NLAThinProductBlocking.blockCount L.inner L.order+8) saved=some g := by simpa using hG
  have he : execute (tallSkinnyProgram K scheme)
      (28+tz+(3*NLAThinProductBlocking.blockCount L.rows L.order+8)+2+
        (3*NLAThinProductBlocking.blockCount L.inner L.order+8)+4) s=some t := by
    rw [execute_add,execute_add,execute_add,execute_add,execute_add,
      hs,Option.bind_some,hz,Option.bind_some,hRplain,Option.bind_some,hRS2,Option.bind_some,hGplain,Option.bind_some]
    exact hIS4
  have hMemory : t.memory=z.memory:=hism.trans (hgm.trans (hrsm.trans hrm))
  refine ⟨_,t,he,hpt,by omega,⟨hct,hFinalRows,hFinalInner⟩,hOuter.1,hOuter.2,?_,?_,?_,?_⟩
  · intro i hi
    rw [hMemory]
    exact hZero i hi
  · intro i hi
    exact (congrFun hMemory i).trans ((hzm i hi).trans (congrFun hsm i))
  · intro i hi
    exact (hisi i hi).trans ((hgi i (by omega)).trans
      ((hrsi i hi).trans ((hri i (by omega)).trans ((hzi i hi).trans (hsi i hi)))))
  · intro i hi
    exact (congrFun hisr i).trans ((congrFun hgr i).trans ((congrFun hrsr i).trans
      ((congrFun hrr i).trans ((hzr i hi).trans (congrFun hsr i)))))

end NLAFFTClientPolynomialTallSkinnyPrelude
