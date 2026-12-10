module

public import SpectralRegularisation.Implementation.BalancedRecoveryFactorCircleWork
public import SpectralRegularisation.Implementation.BalancedRecoveryFactorClusterWork
public import SpectralRegularisation.Implementation.BalancedRecoveryReservedOutputWork
public import SpectralRegularisation.Implementation.BalancedRecoveryUniformClockWork

@[expose] public section

/-! SAME-code fresh-base strengthening. The original proofs and runtime code
are frozen and unchanged. The copied circle/cluster/Reserve compositions are
attributed to their original author /root/lemma_scope with zero duplicate
credit; new content retains the physical inner-base lower bound already derived
by RawCircle and the cluster exact pointer. No lower bound is assumed at a
raw-input endpoint. Cleanup preserves16 and charged Reserve only increasesfront. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryFactorFreshness
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABalancedRecoveryTaggedBranch NLABalancedRecoveryFactorProgram
  NLABalancedRecoveryFactorOutput NLABalancedRecoveryAffineCache
  NLABrentKungTraceFunctional NLABalancedRecoveryCircleProgram NLARootCircleNormalizationMath
  NLABalancedRecoveryStageSequence NLABalancedRecoveryReservedOutput
open scoped BigOperators

theorem selected_index_frame (first second selected : Program) (s u v : MachineState) (ticks i : ℕ)
    (hpc : s.pc=0)
    (hSelect : (s.indices 32011=1 ∧ selected=first) ∨ (s.indices 32011=2 ∧ selected=second))
    (hRun : execute selected ticks (inputState s)=some u) (hHalt : Halted selected u)
    (hWhole : execute (choiceProgram first second) (ticks+8) s=some v)
    (hi : i∉[32013,32002,32011]) : v.indices i=u.indices i := by
  obtain ⟨w,hW,hWH,hSrc,hTag,hMem,hReal,hIdx⟩:=execute_selected first second selected s u ticks hpc hSelect hRun hHalt
  have hW' : execute (choiceProgram first second) (ticks+8) s=some w := by
    simpa only [show 4+ticks+1+3=ticks+8 by omega] using hW
  have heq : v=w := Option.some.inj (hWhole.symm.trans hW')
  rw [heq];exact hIdx i hi

theorem factorProgram_circle_fresh (radix power m bits k psrc B : ℕ)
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
      Output m k bits 1 psrc B p q c s final ∧ B ≤ final.indices 16 := by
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
  have hLowerV : B ≤ v.indices 16 := by
    rw [selected_index_frame (NLABalancedRecoveryRawCircle.rawProgram radix power) (NLABalancedRecoveryClusterPair.pairProgram radix) (NLABalancedRecoveryRawCircle.rawProgram radix power) s u v t 16 hpc
      (Or.inl ⟨hTag,rfl⟩) hRun hHalt hVRun (by decide)]
    exact hOutLower
  refine ⟨t+8,v,innerModel k c r row,hVRun,hVHalt,?_,hOutput,hLowerV⟩
  push_cast at hClock ⊢
  linarith only [hClock]

theorem factorProgram_cluster_fresh (radix power m bits k psrc B : ℕ) (hRadix : 2 ≤ radix) (hk : k ≤ m)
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
      Output m k bits 2 psrc B p ((X-C c)^k) c s final ∧ B ≤ final.indices 16 := by
  have im : (inputState s).indices 32000=m := (input_index_frame s _ (by decide)).trans hM
  have ik : (inputState s).indices 32009=k := (input_index_frame s _ (by decide)).trans hK
  have ip : (inputState s).indices 33302=psrc := (input_index_frame s _ (by decide)).trans hOriginal
  have isrc : (inputState s).indices 32002=psrc := (input_index_frame s _ (by decide)).trans hSource
  have ib : (inputState s).indices 32003=B := (input_index_frame s _ (by decide)).trans hB
  obtain ⟨t,u,hRun,hHalt,hClock,h0,h16,h40,h41,h42,h43,h44,h03,hm,hk',hs,hF,hG,hGMonic,hGDegree,hCentre,hMem,hIdx,hReal⟩:=
    NLABalancedRecoveryClusterPair.pairProgram_correct radix m k psrc B hRadix hk p hp hdp hpBefore c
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
  exact ⟨t+8,v,hVRun,hVHalt,by omega,hOutput,hLowerV⟩

theorem append_reserve_fresh (radix power m k bits tag psrc B ticks : ℕ)
    (p q : ℂ[X]) (c : ℂ) (s u : MachineState)
    (hRun : execute (factorProgram radix power) ticks s=some u)
    (hHalt : Halted (factorProgram radix power) u)
    (O : Output m k bits tag psrc B p q c s u) (hLower : B ≤ u.indices 16) :
    ∃ total final,execute (recoveryProgram radix power) total s=some final ∧
      Halted (recoveryProgram radix power) final ∧ total ≤ ticks+13 ∧
      Output m k bits tag psrc B p q c s final ∧
      final.indices 16+2*(k+1) ≤ final.indices 18 ∧
      final.indices 17+2*(m-k+1) ≤ final.indices 18 ∧ B ≤ final.indices 16 := by
  obtain ⟨tr,v,hRRun,hRHalt,hRClock,hR18,hR03,hR44,hRFront,hFSpan,hGSpan,hMem,hReal,hIdx⟩:=
    NLABalancedRecoveryReserve.reserveProgram_correct {u with pc:=0} rfl
  have idx (i : ℕ) (hi : i∉[18,32003,32035,32036,32037,32038,32044]) : v.indices i=u.indices i := hIdx i hi
  have core : Core m k bits tag psrc B p q c s v := by
    refine {
      count:=(idx 0 (by decide)).trans O.core.count
      degree_arg:=(idx 32000 (by decide)).trans O.core.degree_arg
      factor_degree_arg:=(idx 32009 (by decide)).trans O.core.factor_degree_arg
      bits_arg:=(idx 32010 (by decide)).trans O.core.bits_arg
      original_arg:=(idx 33302 (by decide)).trans O.core.original_arg
      cached_tag:=(idx 32039 (by decide)).trans O.core.cached_tag
      inner_arg:=?_,outer_arg:=?_,inner_count:=?_,outer_count:=?_
      frontier_arg:=hR44,arena_arg:=hR03
      inner_monic:=O.core.inner_monic,inner_degree:=O.core.inner_degree
      outer_monic:=O.core.outer_monic,outer_degree:=O.core.outer_degree
      inner_words:=?_,outer_words:=?_,inner_roots:=O.core.inner_roots,outer_roots:=O.core.outer_roots
      residual:=O.core.residual,centre:=?_,memory_frame:=?_,parent_frame:=?_,index_frame:=?_,real_frame:=?_ }
    · rw [idx 32040 (by decide),idx 16 (by decide)];exact O.core.inner_arg
    · rw [idx 32041 (by decide),idx 17 (by decide)];exact O.core.outer_arg
    · exact (idx 32042 (by decide)).trans O.core.inner_count
    · exact (idx 32043 (by decide)).trans O.core.outer_count
    · intro i hi;rw [hMem,idx 16 (by decide)];exact O.core.inner_words i hi
    · intro i hi;rw [hMem,idx 17 (by decide)];exact O.core.outer_words i hi
    · rw [hReal];exact O.core.centre
    · intro x hx;rw [hMem];apply O.core.memory_frame x
      change u.indices 18 ≤ v.indices 18 at hRFront
      omega
    · intro i hi;rw [idx i (by
        simp [parentIndices] at hi
        rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]
      exact O.core.parent_frame i hi
    · intro i hi;rw [idx i (by
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];omega)]
      exact O.core.index_frame i hi
    · intro i hi;rw [hReal];exact O.core.real_frame i hi
  have out : Output m k bits tag psrc B p q c s v :=
    ⟨core,(idx 32002 (by decide)).trans O.source_arg,(idx 32011 (by decide)).trans O.tag_arg⟩
  have hAll:=execute_sequence (factorProgram radix power) NLABalancedRecoveryReserve.reserveProgram
    s u v ticks tr hRun hHalt hRRun
  have hStop:=halted_sequence (factorProgram radix power) NLABalancedRecoveryReserve.reserveProgram v hRHalt
  refine ⟨ticks+1+tr,relocateState (factorProgram radix power).length v,hAll,hStop,by omega,?_,?_,?_,?_⟩
  · simpa only [relocateState] using Output.pc_transfer out s.pc ((factorProgram radix power).length+v.pc)
  · change v.indices 16+2*(k+1) ≤ v.indices 18
    rwa [core.inner_count] at hFSpan
  · change v.indices 17+2*(m-k+1) ≤ v.indices 18
    rwa [core.outer_count] at hGSpan
  · change B ≤ v.indices 16
    rw [idx 16 (by decide)];exact hLower


theorem recoveryProgram_circle_with_rate_fresh (m bits k psrc B : ℕ)
    (hm : 2 ≤ m) (hk : k<m)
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
      execute NLABalancedRecoveryUniformClock.recoveryProgram ticks s=some final ∧ Halted NLABalancedRecoveryUniformClock.recoveryProgram final ∧
      (ticks:ℝ) ≤ NLABalancedRecoveryUniformClock.bound m bits ∧
      Output m k bits 1 psrc B p q c s final ∧
      final.indices 16+2*(k+1) ≤ final.indices 18 ∧
      final.indices 17+2*(m-k+1) ≤ final.indices 18 ∧ B ≤ final.indices 16 ∧ B ≤ final.indices 18 := by
  obtain ⟨t,u,q,hRun,hHalt,hClock,O,hLower⟩:=factorProgram_circle_fresh 4 2 m bits k psrc B
    (by decide) (by decide) hm hk p hp hdp c r sigma hc hr hr16 hsigma hGap hRoots roots hNormalized hFactor
    hInside hOutside hUnit hpBefore s hpc hM hK hBits hSource hB hOriginal hTag hC hR hPW
  obtain ⟨T,v,hRunV,hHaltV,hClockV,OV,hF,hG,hLowerV⟩:=append_reserve_fresh 4 2 m k bits 1 psrc B t
    p q c s u hRun hHalt O hLower
  have hTR : (T:ℝ) ≤ (t:ℝ)+13 := by exact_mod_cast hClockV
  have hFull:=NLABalancedRecoveryUniformClock.circle_clock_bound m bits k hm (by omega)
  refine ⟨T,v,q,hRunV,hHaltV,?_,OV,hF,hG,hLowerV,by omega⟩
  push_cast at hClock hFull ⊢
  linarith

theorem recoveryProgram_cluster_with_rate_fresh (m bits k psrc B : ℕ) (hm : 2 ≤ m) (hk : k ≤ m)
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
    ∃ ticks final,execute NLABalancedRecoveryUniformClock.recoveryProgram ticks s=some final ∧
      Halted NLABalancedRecoveryUniformClock.recoveryProgram final ∧
      (ticks:ℝ) ≤ NLABalancedRecoveryUniformClock.bound m bits ∧
      Output m k bits 2 psrc B p ((X-C c)^k) c s final ∧
      final.indices 16+2*(k+1) ≤ final.indices 18 ∧
      final.indices 17+2*(m-k+1) ≤ final.indices 18 ∧ B ≤ final.indices 16 ∧ B ≤ final.indices 18 := by
  obtain ⟨t,u,hRun,hHalt,hClock,O,hLower⟩:=factorProgram_cluster_fresh 4 2 m bits k psrc B
    (by decide) hk p hp hdp a b hFactor ha hb c hc hClose hpBefore s hpc hM hK hBits hSource hB hOriginal hTag hC hPW
  obtain ⟨T,v,hRunV,hHaltV,hClockV,OV,hF,hG,hLowerV⟩:=append_reserve_fresh 4 2 m k bits 2 psrc B t
    p ((X-C c)^k) c s u hRun hHalt O hLower
  have hT : T ≤ NLARootCirclePreparationExecution.preparationClock 4 k+8*(k+1)+69+
      NLABalancedRecoveryQuotientProgram.rootClock 4 m k := by omega
  have hTR : (T:ℝ) ≤ (NLARootCirclePreparationExecution.preparationClock 4 k+8*(k+1)+69+
      NLABalancedRecoveryQuotientProgram.rootClock 4 m k:ℕ) := by exact_mod_cast hT
  exact ⟨T,v,hRunV,hHaltV,hTR.trans (NLABalancedRecoveryUniformClock.cluster_clock_bound m bits k hm hk),OV,hF,hG,hLowerV,by omega⟩

end NLABalancedRecoveryFactorFreshness
end
