module

public import SpectralRegularisation.Implementation.BalancedRecoveryCircleFrontierWork
public import SpectralRegularisation.Implementation.BalancedRecoveryFactorFreshnessWork

@[expose] public section

/-! SAME ordinary factor choice and charged Reserve, retaining upper fronts.
The caps are derived from executed stages. Trace/cap premises occur only in
the local append compiler lemma; the branch endpoints construct them from
ordinary words and mathematical domain proofs. Frozen old code is unchanged.
Attribution: original strict-output proofs reused credit0. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryFactorFrontier
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABalancedRecoveryTaggedBranch NLABalancedRecoveryFactorProgram
  NLABalancedRecoveryFactorOutput NLABalancedRecoveryAffineCache
  NLABrentKungTraceFunctional NLABalancedRecoveryCircleProgram NLARootCircleNormalizationMath
  NLABalancedRecoveryStageSequence NLABalancedRecoveryReservedOutput
  NLABalancedRecoveryFactorFreshness NLABalancedRecoveryFrontierLayout
open scoped BigOperators

theorem factorProgram_circle_bounded (radix power m bits k psrc B : ℕ)
    (hRadix : 2 ≤ radix) (hPower : 0<power) (hFixed : power=2) (hm : 2 ≤ m) (hk : k<m)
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
      Output m k bits 1 psrc B p q c s final ∧ B ≤ final.indices 16 ∧
      final.indices 18≤rawCircleEnd radix m k B ∧
      final.indices 16≤final.indices 18 ∧ final.indices 17≤final.indices 18 := by
  classical
  have im : (inputState s).indices 32000=m := (input_index_frame s _ (by decide)).trans hM
  have ik : (inputState s).indices 32009=k := (input_index_frame s _ (by decide)).trans hK
  have ibits : (inputState s).indices 32010=bits := (input_index_frame s _ (by decide)).trans hBits
  have ip : (inputState s).indices 33302=psrc := (input_index_frame s _ (by decide)).trans hOriginal
  have isrc : (inputState s).indices 32002=psrc := (input_index_frame s _ (by decide)).trans hSource
  have ib : (inputState s).indices 32003=B := (input_index_frame s _ (by decide)).trans hB
  obtain ⟨t,u,row,hRun,hHalt,hClock,h0,hk',hm',h40,h41,h42,h43,h44,h03,
    hq,hqd,hQ,hQd,hF,hG,hAccuracy,hCentre,hRadius,hInverse,hOutLower,hSpan,hMem,hIdx,hReal,hUpper,hOuter⟩:=
    NLABalancedRecoveryCircleFrontier.rawProgram_correct radix power m bits k psrc B hRadix hPower hFixed hm hk p hp hdp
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
  have hLowerV : B ≤ v.indices 16 := by
    rw [selected_index_frame (NLABalancedRecoveryRawCircle.rawProgram radix power) (NLABalancedRecoveryClusterPair.pairProgram radix) (NLABalancedRecoveryRawCircle.rawProgram radix power) s u v t 16 hpc
      (Or.inl ⟨hTag,rfl⟩) hRun hHalt hVRun (by decide)]
    exact hOutLower
  have hIndexV (i : ℕ) (hi : i∉[32013,32002,32011]) : v.indices i=u.indices i :=
    selected_index_frame (NLABalancedRecoveryRawCircle.rawProgram radix power) (NLABalancedRecoveryClusterPair.pairProgram radix)
      (NLABalancedRecoveryRawCircle.rawProgram radix power) s u v t i hpc (Or.inl ⟨hTag,rfl⟩) hRun hHalt hVRun hi
  have hUpperV : v.indices 18≤rawCircleEnd radix m k B := (hIndexV 18 (by decide)).trans_le hUpper
  have hInnerV : v.indices 16≤v.indices 18 := by rw [hIndexV 16 (by decide),hIndexV 18 (by decide)];omega
  have hOuterV : v.indices 17≤v.indices 18 := by rw [hIndexV 17 (by decide),hIndexV 18 (by decide)];exact hOuter
  refine ⟨t+8,v,innerModel k c r row,hVRun,hVHalt,?_,hOutput,hLowerV,hUpperV,hInnerV,hOuterV⟩
  push_cast at hClock ⊢
  linarith only [hClock]

theorem factorProgram_cluster_bounded (radix power m bits k psrc B : ℕ) (hRadix : 2 ≤ radix) (hk : k ≤ m)
    (p : ℂ[X]) (hp : p.Monic) (hdp : p.natDegree=m)
    (a : Fin k→ℂ) (b : Fin (m-k)→ℂ) (hFactor : p=rootPolynomial a*rootPolynomial b)
    (ha : ∀ i,‖a i‖ ≤ 1) (hb : ∀ i,‖b i‖ ≤ 1)
    (c : ℂ) (hc : ‖c‖ ≤ 2)
    (hClose : ∀ i,‖a i-c‖ ≤ (1/2:ℝ)^(bits+20*m+20)/2)
    (hpBefore : psrc+2*(m+1) ≤ B)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 32000=m) (hK : s.indices 32009=k)
    (hBits : s.indices 32010=bits) (hSource : s.indices 32002=psrc) (hB : s.indices 32003=B)
    (hOriginal : s.indices 33302=psrc) (hTag : s.indices 32011=2) (hC : centre s=c)
    (hPW : ∀ i<m+1,readComplex s.memory psrc i=p.coeff i) :
    ∃ ticks final,execute (factorProgram radix power) ticks s=some final ∧
      Halted (factorProgram radix power) final ∧
      ticks ≤ NLARootCirclePreparationExecution.preparationClock radix k+8*(k+1)+56+
        NLABalancedRecoveryQuotientProgram.rootClock radix m k ∧
      Output m k bits 2 psrc B p ((X-C c)^k) c s final ∧ B ≤ final.indices 16 ∧
      final.indices 18≤clusterEnd radix m k B ∧
      final.indices 16≤final.indices 18 ∧ final.indices 17≤final.indices 18 := by
  have im : (inputState s).indices 32000=m := (input_index_frame s _ (by decide)).trans hM
  have ik : (inputState s).indices 32009=k := (input_index_frame s _ (by decide)).trans hK
  have ip : (inputState s).indices 33302=psrc := (input_index_frame s _ (by decide)).trans hOriginal
  have isrc : (inputState s).indices 32002=psrc := (input_index_frame s _ (by decide)).trans hSource
  have ib : (inputState s).indices 32003=B := (input_index_frame s _ (by decide)).trans hB
  obtain ⟨t,u,hRun,hHalt,hClock,h0,h16,h40,h41,h42,h43,h44,h03,hm,hk',hs,hF,hG,hGMonic,hGDegree,hCentre,hMem,hIdx,hReal,hEnd,hOuter⟩:=
    NLABalancedRecoveryCircleFrontier.clusterPairProgram_correct radix m k psrc B hRadix hk p hp hdp hpBefore c
      (inputState s) rfl im ik ip isrc ib hC hPW
  have protect (i : ℕ) (hi : 3610 ≤ i)
      (hnM : i∉NLABalancedRecoveryMonomialProgram.privateIndices)
      (hnB : i∉NLABalancedRecoveryBackProgram.privateIndices)
      (hnQ : i∉NLABalancedRecoveryQuotientProgram.privateIndices)
      (hnI : i∉[32013,32039,32014]) : u.indices i=s.indices i :=
    (hIdx i hi hnM hnB hnQ).trans (input_index_frame s i hnI)
  have hQuality:=NLABalancedRecoveryClusterPair.cluster_pair_quality bits m k hk a b ha hb c hc hClose
  dsimp only at hQuality
  rw [←hFactor] at hQuality
  obtain ⟨hq,hqd,hQ,hQd,hqRoots,hQRoots,hResidual⟩:=hQuality
  have core : Core m k bits 2 psrc B p ((X-C c)^k) c s u := by
    refine {
      count:=h0,degree_arg:=hm,factor_degree_arg:=hk'
      bits_arg:=(protect 32010 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hBits
      original_arg:=(protect 33302 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hOriginal
      cached_tag:=?_,inner_arg:=h40,outer_arg:=h41,inner_count:=h42,outer_count:=h43
      frontier_arg:=h44,arena_arg:=h03,inner_monic:=hq,inner_degree:=hqd
      outer_monic:=hQ,outer_degree:=hQd,inner_words:=hF,outer_words:=hG
      inner_roots:=hqRoots,outer_roots:=hQRoots,residual:=hResidual,centre:=hCentre
      memory_frame:=hMem,parent_frame:=?_,index_frame:=?_,real_frame:=hReal }
    · exact (hIdx 32039 (by decide) (by decide) (by decide) (by decide)).trans
        (by simpa [inputState] using hTag)
    · intro i hi
      simp [parentIndices] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        exact protect _ (by decide) (by decide) (by decide) (by decide) (by decide)
    · intro i hi
      apply protect i (by omega)
      · simp only [NLABalancedRecoveryMonomialProgram.privateIndices,List.mem_cons,List.not_mem_nil,or_false,not_or];omega
      · simp only [NLABalancedRecoveryBackProgram.privateIndices,NLARootCirclePreparationData.indexScratch,
          List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or];omega
      · simp only [NLABalancedRecoveryQuotientProgram.privateIndices,List.mem_cons,List.not_mem_nil,or_false,not_or];omega
      · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];omega
  obtain ⟨v,hVRun,hVHalt,hOutput⟩:=finalize_selected
    (NLABalancedRecoveryRawCircle.rawProgram radix power) (NLABalancedRecoveryClusterPair.pairProgram radix)
    (NLABalancedRecoveryClusterPair.pairProgram radix) m k bits 2 psrc B t p ((X-C c)^k) c s u hpc
    (Or.inr ⟨hTag,rfl⟩) hRun hHalt core
  have hLowerV : B ≤ v.indices 16 := by
    rw [selected_index_frame (NLABalancedRecoveryRawCircle.rawProgram radix power) (NLABalancedRecoveryClusterPair.pairProgram radix) (NLABalancedRecoveryClusterPair.pairProgram radix) s u v t 16 hpc
      (Or.inr ⟨hTag,rfl⟩) hRun hHalt hVRun (by decide)]
    exact (by rw [h16];omega)
  have hIndexV (i : ℕ) (hi : i∉[32013,32002,32011]) : v.indices i=u.indices i :=
    selected_index_frame (NLABalancedRecoveryRawCircle.rawProgram radix power) (NLABalancedRecoveryClusterPair.pairProgram radix)
      (NLABalancedRecoveryClusterPair.pairProgram radix) s u v t i hpc (Or.inr ⟨hTag,rfl⟩) hRun hHalt hVRun hi
  have hUpperV : v.indices 18≤clusterEnd radix m k B := by rw [hIndexV 18 (by decide),hEnd]
  have hInnerU : u.indices 16≤u.indices 18 := by
    rw [h16,hEnd]
    unfold clusterEnd NLABalancedRecoveryQuotientProgram.workspaceEnd
      NLABalancedRecoveryQuotientProgram.workBase NLARootCirclePreparationProgram.workspaceEnd
    omega
  have hInnerV : v.indices 16≤v.indices 18 := by rw [hIndexV 16 (by decide),hIndexV 18 (by decide)];exact hInnerU
  have hOuterV : v.indices 17≤v.indices 18 := by rw [hIndexV 17 (by decide),hIndexV 18 (by decide)];exact hOuter
  refine ⟨t+8,v,hVRun,hVHalt,by omega,hOutput,hLowerV,hUpperV,hInnerV,hOuterV⟩


theorem append_reserve_bounded (radix power m k bits tag psrc B ticks cap : ℕ)
    (hk : k≤m) (p q : ℂ[X]) (c : ℂ) (s u : MachineState)
    (hRun : execute (factorProgram radix power) ticks s=some u)
    (hHalt : Halted (factorProgram radix power) u)
    (O : Output m k bits tag psrc B p q c s u)
    (hCap : u.indices 18≤cap) (hInner : u.indices 16≤u.indices 18) (hOuter : u.indices 17≤u.indices 18) :
    ∃ total final,execute (recoveryProgram radix power) total s=some final ∧
      Halted (recoveryProgram radix power) final ∧ total≤ticks+13 ∧
      Output m k bits tag psrc B p q c s final ∧
      final.indices 16+2*(k+1)≤final.indices 18 ∧
      final.indices 17+2*(m-k+1)≤final.indices 18 ∧ final.indices 18≤cap+2*(m+1) := by
  obtain ⟨total,v,hVRun,hVHalt,hClock,Ov,hF,hG⟩:=append_reserve radix power m k bits tag psrc B ticks p q c s u hRun hHalt O
  obtain ⟨tr,w,hRRun,hRHalt,hRClock,hR18,hR03,hR44,hRFront,hFSpan,hGSpan,hMem,hReal,hIdx⟩:=
    NLABalancedRecoveryReserve.reserveProgram_correct {u with pc:=0} rfl
  have hAll:=execute_sequence (factorProgram radix power) NLABalancedRecoveryReserve.reserveProgram s u w ticks tr hRun hHalt hRRun
  have hStop:=halted_sequence (factorProgram radix power) NLABalancedRecoveryReserve.reserveProgram w hRHalt
  have same:=(execute_halted_trace_unique _ _ _ _ _ _ hVRun hAll hVHalt hStop).2
  have hFront : v.indices 18=NLABalancedRecoveryReserve.frontier u := by rw [same];exact hR18
  refine ⟨total,v,hVRun,hVHalt,hClock,Ov,hF,hG,?_⟩
  rw [hFront]
  unfold NLABalancedRecoveryReserve.frontier NLABalancedRecoveryReserve.innerEnd NLABalancedRecoveryReserve.outerEnd
  rw [O.core.inner_count,O.core.outer_count]
  omega

theorem recoveryProgram_cluster_bounded (radix power m bits k psrc B : ℕ) (hRadix : 2 ≤ radix) (hk : k ≤ m)
    (p : ℂ[X]) (hp : p.Monic) (hdp : p.natDegree=m)
    (a : Fin k→ℂ) (b : Fin (m-k)→ℂ) (hFactor : p=rootPolynomial a*rootPolynomial b)
    (ha : ∀ i,‖a i‖ ≤ 1) (hb : ∀ i,‖b i‖ ≤ 1)
    (c : ℂ) (hc : ‖c‖ ≤ 2)
    (hClose : ∀ i,‖a i-c‖ ≤ (1/2:ℝ)^(bits+20*m+20)/2)
    (hpBefore : psrc+2*(m+1) ≤ B)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 32000=m) (hK : s.indices 32009=k)
    (hBits : s.indices 32010=bits) (hSource : s.indices 32002=psrc) (hB : s.indices 32003=B)
    (hOriginal : s.indices 33302=psrc) (hTag : s.indices 32011=2) (hC : centre s=c)
    (hPW : ∀ i<m+1,readComplex s.memory psrc i=p.coeff i) :
    ∃ ticks final,execute (recoveryProgram radix power) ticks s=some final ∧
      Halted (recoveryProgram radix power) final ∧
      ticks ≤ NLARootCirclePreparationExecution.preparationClock radix k+8*(k+1)+69+
        NLABalancedRecoveryQuotientProgram.rootClock radix m k ∧
      Output m k bits 2 psrc B p ((X-C c)^k) c s final ∧
      final.indices 16+2*(k+1) ≤ final.indices 18 ∧
      final.indices 17+2*(m-k+1) ≤ final.indices 18 ∧ final.indices 18≤factorEnd radix m k B := by
  obtain ⟨t,u,hRun,hHalt,hClock,O,hLower,hUpper,hInner,hOuter⟩:=
    NLABalancedRecoveryFactorFrontier.factorProgram_cluster_bounded radix power m bits k psrc B hRadix hk p hp hdp a b hFactor ha hb c hc hClose hpBefore
      s hpc hM hK hBits hSource hB hOriginal hTag hC hPW
  obtain ⟨T,v,hVRun,hVHalt,hT,hOutput,hF,hG,hBound⟩:=append_reserve_bounded
    radix power m k bits 2 psrc B t (clusterEnd radix m k B) hk p ((X-C c)^k) c s u hRun hHalt O hUpper hInner hOuter
  refine ⟨T,v,hVRun,hVHalt,by omega,hOutput,hF,hG,?_⟩
  exact hBound.trans (Nat.add_le_add_right (le_max_right _ _) _)


theorem recoveryProgram_circle_bounded (radix power m bits k psrc B : ℕ)
    (hRadix : 2 ≤ radix) (hPower : 0<power) (hFixed : power=2) (hm : 2 ≤ m) (hk : k<m)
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
      execute (recoveryProgram radix power) ticks s=some final ∧ Halted (recoveryProgram radix power) final ∧
      (ticks:ℝ) ≤ NLABalancedRecoveryLaurentExecution.laurentBudget radix power m bits+
        (NLARootCirclePreparationExecution.preparationClock radix m+
          (32*k+60+NLABalancedRecoveryExpReverseProgram.rootClock radix k)+
          (NLARootCirclePreparationExecution.preparationClock radix k+30)+25+
            NLABalancedRecoveryQuotientProgram.rootClock radix m k:ℕ) ∧
      Output m k bits 1 psrc B p q c s final ∧
      final.indices 16+2*(k+1) ≤ final.indices 18 ∧
      final.indices 17+2*(m-k+1) ≤ final.indices 18 ∧ final.indices 18≤factorEnd radix m k B := by
  obtain ⟨t,u,q,hRun,hHalt,hClock,O,hLower,hUpper,hInner,hOuter⟩:=
    NLABalancedRecoveryFactorFrontier.factorProgram_circle_bounded radix power m bits k psrc B hRadix hPower hFixed hm hk p hp hdp c r sigma hc hr hr16 hsigma hGap hRoots roots hNormalized hFactor hInside hOutside hUnit hpBefore
      s hpc hM hK hBits hSource hB hOriginal hTag hC hR hPW
  obtain ⟨T,v,hVRun,hVHalt,hT,hOutput,hF,hG,hBound⟩:=append_reserve_bounded
    radix power m k bits 1 psrc B t (rawCircleEnd radix m k B) (le_of_lt hk) p q c s u hRun hHalt O hUpper hInner hOuter
  refine ⟨T,v,q,hVRun,hVHalt,?_,hOutput,hF,hG,by exact hBound.trans (Nat.add_le_add_right (le_max_left _ _) _)⟩
  have hTR : (T:ℝ) ≤ (t:ℝ)+13 := by exact_mod_cast hT
  · push_cast at hClock ⊢
    linarith only [hClock,hTR]

end NLABalancedRecoveryFactorFrontier
end
