module

public import SpectralRegularisation.Implementation.BalancedRecoveryFactorProgramWork
public import SpectralRegularisation.Implementation.BalancedRecoveryCirclePairQualityWork

@[expose] public section

/-! SAME fixed factorProgram, ordinary circle-tag input and genuine occurrence
geometry, to physical original-coordinate factors with strict residual. All
normalization/recovery/inverse/row/exp/quotient traces are derived internally. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryFactorCircle
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABalancedRecoveryTaggedBranch NLABalancedRecoveryFactorProgram
  NLABalancedRecoveryFactorOutput NLABalancedRecoveryAffineCache
  NLABrentKungTraceFunctional NLABalancedRecoveryCircleProgram NLARootCircleNormalizationMath
open scoped BigOperators

theorem factorProgram_circle (radix power m bits k psrc B : ℕ)
    (hRadix : 2 ≤ radix) (hPower : 0<power) (hm : 2 ≤ m) (hk : k<m)
    (p : ℂ[X]) (hp : p.Monic) (hdp : p.natDegree=m)
    (c : ℂ) (r sigma : ℝ) (hc : ‖c‖ ≤ 16) (hr : 0<r) (hr16 : r ≤ 16) (hsigma : 0<sigma)
    (hGap : 1 ≤ (2:ℝ)^22*m*sigma)
    (hRoots : ∀ z,(normalizedCircle m c r p).IsRoot z → ‖z‖ ≤ 1-sigma ∨ 1+sigma ≤ ‖z‖)
    (roots : Fin m→ℂ)
    (hNormalized : normalizedCircle m c r p=rootPolynomial roots)
    (hFactor : p=rootPolynomial (fun i=>c+(r:ℂ)*roots i))
    (hInside : ∀ i:Fin m,i.val<k → ‖roots i‖ ≤ 1-sigma)
    (hOutside : ∀ i:Fin m,k ≤ i.val → 1+sigma ≤ ‖roots i‖)
    (hUnit : ∀ i,‖c+(r:ℂ)*roots i‖ ≤ 1)
    (hpBefore : psrc+2*(m+1) ≤ B)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 32000=m) (hK : s.indices 32009=k)
    (hBits : s.indices 32010=bits) (hSource : s.indices 32002=psrc) (hB : s.indices 32003=B)
    (hOriginal : s.indices 33302=psrc) (hTag : s.indices 32011=1) (hC : centre s=c) (hR : radius s=r)
    (hPW : ∀ i<m+1,readComplex s.memory psrc i=p.coeff i) :
    ∃ ticks final q,
      execute (factorProgram radix power) ticks s=some final ∧ Halted (factorProgram radix power) final ∧
      (ticks:ℝ) ≤ NLABalancedRecoveryLaurentExecution.laurentBudget radix power m bits+
        (NLARootCirclePreparationExecution.preparationClock radix m+
          (32*k+60+NLABalancedRecoveryExpReverseProgram.rootClock radix k)+
          (NLARootCirclePreparationExecution.preparationClock radix k+30)+12+
            NLABalancedRecoveryQuotientProgram.rootClock radix m k:ℕ) ∧
      Output m k bits 1 psrc B p q c s final := by
  classical
  have im : (inputState s).indices 32000=m := (input_index_frame s _ (by decide)).trans hM
  have ik : (inputState s).indices 32009=k := (input_index_frame s _ (by decide)).trans hK
  have ibits : (inputState s).indices 32010=bits := (input_index_frame s _ (by decide)).trans hBits
  have ip : (inputState s).indices 33302=psrc := (input_index_frame s _ (by decide)).trans hOriginal
  have isrc : (inputState s).indices 32002=psrc := (input_index_frame s _ (by decide)).trans hSource
  have ib : (inputState s).indices 32003=B := (input_index_frame s _ (by decide)).trans hB
  obtain ⟨t,u,row,hRun,hHalt,hClock,h0,hk',hm',h40,h41,h42,h43,h44,h03,
    hq,hqd,hQ,hQd,hF,hG,hAccuracy,hCentre,hRadius,hInverse,hOutLower,hSpan,hMem,hIdx,hReal⟩:=
    NLABalancedRecoveryRawCircle.rawProgram_correct radix power m bits k psrc B hRadix hPower hm hk p hp hdp
      c r sigma hr hsigma hGap hRoots hpBefore (inputState s) rfl im ik ibits isrc ib ip hC hR hPW
  let inside:Finset (Fin m):=Finset.univ.filter (fun i=>i.val<k)
  have hRowError : ∀ j<m,‖row.coeff j-∑ i:Fin m,if i.val<k then roots i^j else 0‖ ≤
      (1/2:ℝ)^(bits+40*m+40+Nat.clog 2 (m+1)) := by
    intro j hj
    have h:=hAccuracy roots hNormalized inside
      (by intro i hi;exact hInside i ((Finset.mem_filter.mp hi).2))
      (by intro i hi;exact hOutside i (by simpa [inside] using hi)) j hj
    simpa only [inside,Finset.mem_filter,Finset.mem_univ,true_and,
      NLABalancedCircleRecoveryPrecision.recoveryBits] using h
  have hQuality:=NLABalancedRecoveryCirclePairQuality.circle_pair_quality bits m k hk roots
    (by intro i hi;linarith only [hInside i hi,hsigma]) row hRowError c r hc hr hr16 hUnit
  dsimp only at hQuality
  rw [←hFactor] at hQuality
  obtain ⟨hq',hqd',hQ',hQd',hqRoots,hQRoots,hResidual⟩:=hQuality
  have protect (i : ℕ) (hi : 16020 ≤ i)
      (hnF : i∉NLARootCirclePreparationData.indexScratch) (hnC : i∉privateIndices)
      (hnQ : i∉NLABalancedRecoveryQuotientProgram.privateIndices)
      (hnI : i∉[32013,32039,32014]) : u.indices i=s.indices i :=
    (hIdx i hi hnF hnC hnQ).trans (input_index_frame s i hnI)
  have core : Core m k bits 1 psrc B p (innerModel k c r row) c s u := by
    refine {
      count:=h0,degree_arg:=hm',factor_degree_arg:=hk'
      bits_arg:=(protect 32010 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hBits
      original_arg:=(protect 33302 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hOriginal
      cached_tag:=?_,inner_arg:=h40,outer_arg:=h41,inner_count:=h42,outer_count:=h43
      frontier_arg:=h44,arena_arg:=h03,inner_monic:=hq,inner_degree:=hqd
      outer_monic:=hQ,outer_degree:=hQd,inner_words:=hF,outer_words:=hG
      inner_roots:=hqRoots,outer_roots:=hQRoots,residual:=hResidual,centre:=hCentre
      memory_frame:=hMem,parent_frame:=?_,index_frame:=?_,real_frame:=hReal }
    · exact (hIdx 32039 (by decide) (by decide) (by decide) (by decide)).trans
        (by simpa [inputState] using hTag)
    · intro i hi;simp [parentIndices] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        exact protect _ (by decide) (by decide) (by decide) (by decide) (by decide)
    · intro i hi
      apply protect i (by omega)
      · simp [NLARootCirclePreparationData.indexScratch] <;> omega
      · simp [privateIndices,NLABalancedRecoveryDepthCalls.indexScratch,
          NLADyadicRecoveryPowerExecution.indexScratch,NLABalancedRecoveryBackProgram.privateIndices,
          NLARootCirclePreparationData.indexScratch] <;> omega
      · simp [NLABalancedRecoveryQuotientProgram.privateIndices] <;> omega
      · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];omega
  obtain ⟨v,hVRun,hVHalt,hOutput⟩:=finalize_selected
    (NLABalancedRecoveryRawCircle.rawProgram radix power) (NLABalancedRecoveryClusterPair.pairProgram radix)
    (NLABalancedRecoveryRawCircle.rawProgram radix power) m k bits 1 psrc B t p (innerModel k c r row) c s u hpc
    (Or.inl ⟨hTag,rfl⟩) hRun hHalt core
  refine ⟨t+8,v,innerModel k c r row,hVRun,hVHalt,?_,hOutput⟩
  push_cast at hClock ⊢
  linarith only [hClock]

end NLABalancedRecoveryFactorCircle
end
