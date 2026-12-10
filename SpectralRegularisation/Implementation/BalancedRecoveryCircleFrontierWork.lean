module

public import SpectralRegularisation.Implementation.BalancedRecoveryInverseFrontierWork
public import SpectralRegularisation.Implementation.BalancedRecoveryFrontierLayoutWork
public import SpectralRegularisation.Implementation.BalancedRecoveryRawCircleWork
public import SpectralRegularisation.Implementation.BalancedRecoveryClusterPairWork

@[expose] public section

/-! SAME-code physical frontier bounds. All denominator/GCD/row/exp/BACK/
quotient traces are derived from ordinary arrays. Existing math, clock and
frame conclusions are retained. No allocation certificate is a runtime input.
Attribution: the author's frozen circle/cluster composition proofs reused
credit0; new content retains the actual upper frontier and outer pointer. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryCircleFrontier
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABalancedRecoveryStageSequence NLABalancedRecoveryCircleProgram
  NLABalancedRecoveryAffineCache NLABalancedRecoveryFrontierLayout
open scoped BigOperators

theorem circleProgram_correct_with_span (radix power m bits k source B : ℕ)
    (hRadix : 2 ≤ radix) (hPower : 0<power) (hFixed : power=2) (hm : 2 ≤ m) (hk : k<m)
    (S : ℂ[X]) (hS : S.Monic) (hDegree : S.natDegree=m)
    (sigma : ℝ) (hsigma : 0<sigma) (hGap : 1 ≤ (2:ℝ)^22*m*sigma)
    (hRoots : ∀ z,S.IsRoot z → ‖z‖ ≤ 1-sigma ∨ 1+sigma ≤ ‖z‖)
    (hSeparate : source+2*(m+1) ≤ B) (c : ℂ) (r : ℝ) (hr : 0<r)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 32000=m) (hK : s.indices 32009=k)
    (hBits : s.indices 32010=bits) (hSource : s.indices 32002=source) (hB : s.indices 32003=B)
    (hC : centre s=c) (hR : radius s=r) (hI : inverse s=r⁻¹)
    (hWords : ∀ i<m+1,readComplex s.memory source i=S.coeff i) :
    ∃ ticks final row,
      execute (circleProgram radix power) ticks s=some final ∧ Halted (circleProgram radix power) final ∧
      (ticks:ℝ) ≤ NLABalancedRecoveryLaurentExecution.laurentBudget radix power m bits+
        ((32*k+60+NLABalancedRecoveryExpReverseProgram.rootClock radix k)+
          (NLARootCirclePreparationExecution.preparationClock radix k+30)+2:ℕ) ∧
      final.indices 32009=k ∧ final.indices 32000=m ∧ final.indices 32002=source ∧
      final.indices 32003=final.indices 17 ∧
      (innerModel k c r row).Monic ∧ (innerModel k c r row).natDegree=k ∧
      (∀ i<k+1,readComplex final.memory (final.indices 16) i=(innerModel k c r row).coeff i) ∧
      (∀ roots:Fin m→ℂ,S=NLABrentKungTraceFunctional.rootPolynomial roots → ∀ j<m,
        row.coeff j=∑ i,NLABalancedCirclePowerWeight.weightedPower (roots i)
          (2^(NLABalancedRecoveryInverseExecution.recoveryDepth bits m)) j) ∧
      (∀ roots:Fin m→ℂ,S=NLABrentKungTraceFunctional.rootPolynomial roots →
        ∀ inside:Finset (Fin m),(∀ i∈inside,‖roots i‖ ≤ 1-sigma) →
          (∀ i∉inside,1+sigma ≤ ‖roots i‖) → ∀ j<m,
          ‖row.coeff j-∑ i,if i∈inside then roots i^j else 0‖ ≤
            (1/2:ℝ)^(NLABalancedCircleRecoveryPrecision.recoveryBits bits m)) ∧
      centre final=c ∧ radius final=r ∧ inverse final=r⁻¹ ∧
      (∀ x,x<B ∨ final.indices 17 ≤ x → final.memory x=s.memory x) ∧
      (∀ i,16020 ≤ i → i∉privateIndices → final.indices i=s.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=s.registers i) ∧
      B ≤ final.indices 16 ∧ final.indices 16+2*(k+1) ≤ final.indices 17 ∧
      final.indices 17 ≤ circleEnd radix m k B := by
  obtain ⟨tl,u,A,hLRun,hLHalt,hBA,hLCount,hLOut,hLFront,hLWords,hLAccuracy,hOriginal,
    hLK,hLN,hLBits,hLMem,hLIdx,hLReal,hLClock,hAUpper⟩:=
    NLABalancedRecoveryInverseFrontier.laurentProgram_with_accuracy radix power m bits source B
      hRadix hPower hFixed hm S hS hDegree sigma hsigma hGap hRoots hSeparate s hpc hM hBits hSource hB hWords
  let row:=rowModel m u.memory (u.indices 16)
  have hUK : u.indices 32009=k :=
    (hLIdx 32009 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hK
  have hUM : u.indices 32000=m :=
    (hLIdx 32000 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hM
  have hUS : u.indices 32002=source :=
    (hLIdx 32002 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hSource
  have hSep : u.indices 16+2*(k+1) ≤ u.indices 17 := by rw [hLOut,hLFront];exact laurent_output_separate radix m k A hk
  have hRowWords : ∀ i<k+1,readComplex u.memory (u.indices 16) i=row.coeff i := by
    intro i hi
    exact (rowModel_coeff m (u.indices 16) i u.memory (by omega)).symm
  obtain ⟨te,v,hERun,hEHalt,hEClock,hECount,hEOut,hEFront,hEWords,hEMem,hEIdx,hEReal⟩:=
    NLABalancedRecoveryFactorFromRow.rootProgram_correct radix k (u.indices 16) (u.indices 17) hRadix
      row hSep {u with pc:=0} rfl hUK rfl rfl hRowWords
  let q:=NLABalancedRecoveryFiniteExpError.factorFromTail k row.divX
  have hq : q.Monic:=NLABalancedRecoveryFactorAccuracy.factorFromTail_monic k row.divX
  have hqd : q.natDegree=k:=NLABalancedRecoveryFactorAccuracy.factorFromTail_natDegree k row.divX
  have hVM : v.indices 32000=m := (hEIdx 32000 (by decide) (by decide)).trans hUM
  have hVS : v.indices 32002=source := (hEIdx 32002 (by decide) (by decide)).trans hUS
  have hVK : v.indices 32009=k := (hEIdx 32009 (by decide) (by decide)).trans hUK
  have hVC : centre v=c := by
    change (⟨v.registers 6100,v.registers 6101⟩:ℂ)=c
    rw [hEReal 6100 (by decide),hEReal 6101 (by decide),hLReal 6100 (by decide),hLReal 6101 (by decide)];exact hC
  have hVR : radius v=r := by change v.registers 6102=r;rw [hEReal 6102 (by decide),hLReal 6102 (by decide)];exact hR
  have hVI : inverse v=r⁻¹ := by change v.registers 6103=r⁻¹;rw [hEReal 6103 (by decide),hLReal 6103 (by decide)];exact hI
  have hESep : v.indices 16+2*(k+1) ≤ v.indices 17 := by
    rw [hEOut,hEFront]
    unfold NLABalancedRecoveryExpReverseProgram.workspaceEnd NLAPolynomialExpLayout.workspaceEnd
    omega
  have hQWords : ∀ i<k+1,readComplex v.memory (v.indices 16) i=q.coeff i := by
    intro i hi
    rw [hEOut]
    simpa only [q,NLABalancedRecoveryFiniteExpError.factorFromTail] using hEWords i hi
  obtain ⟨tb,w,hBRun,hBHalt,hBClock,hBM,hBS,hBOut,hBFront,hBArena,hBMonic,hBDegree,hBWords,
    hBC,hBR,hBI,hBMem,hBIdx,hBReal⟩:=
    NLABalancedRecoveryBackExecution.backProgram_correct radix m source k (v.indices 16) (v.indices 17)
      hRadix q hq hqd c r hr hESep {v with pc:=0} rfl hVM hVS hVK rfl rfl hVC hVR hVI hQWords
  have hEBRun:=execute_sequence (NLABalancedRecoveryFactorFromRow.rootProgram radix)
    (NLABalancedRecoveryBackProgram.backProgram radix) {u with pc:=0} v w te tb hERun hEHalt hBRun
  let x:=relocateState (NLABalancedRecoveryFactorFromRow.rootProgram radix).length w
  have hEBHalt:=halted_sequence (NLABalancedRecoveryFactorFromRow.rootProgram radix)
    (NLABalancedRecoveryBackProgram.backProgram radix) w hBHalt
  have hAll:=execute_sequence (NLABalancedRecoveryLaurentProgram.laurentProgram radix power)
    (sequenceProgram (NLABalancedRecoveryFactorFromRow.rootProgram radix) (NLABalancedRecoveryBackProgram.backProgram radix))
    s u x tl (te+1+tb) hLRun hLHalt hEBRun
  let final:=relocateState (NLABalancedRecoveryLaurentProgram.laurentProgram radix power).length x
  have hFinalHalt:=halted_sequence (NLABalancedRecoveryLaurentProgram.laurentProgram radix power)
    (sequenceProgram (NLABalancedRecoveryFactorFromRow.rootProgram radix)
      (NLABalancedRecoveryBackProgram.backProgram radix)) x hEBHalt
  have hRowFront : B ≤ u.indices 17 := by
    have hCompact : A ≤ NLABalancedRecoveryInverseCropProgram.compactBase radix m (4*m+2) A := by
      unfold NLABalancedRecoveryInverseCropProgram.compactBase NLABalancedRecoveryInverseCropProgram.quotientWork
      omega
    have hRaw:=NLABalancedRecoveryLaurentExecution.raw_workspace_base_le radix m
      (NLABalancedRecoveryInverseCropProgram.workspaceEnd radix m (4*m+2) A)
    rw [hLFront]
    unfold NLABalancedRecoveryInverseCropProgram.workspaceEnd at hRaw
    omega
  have hExpFront : u.indices 17 ≤ v.indices 17 := by
    rw [hEFront]
    unfold NLABalancedRecoveryExpReverseProgram.workspaceEnd NLAPolynomialExpLayout.workspaceEnd
    omega
  have hBackFront : v.indices 17 ≤ w.indices 17 := by rw [hBFront];unfold NLARootCirclePreparationProgram.workspaceEnd;omega
  refine ⟨tl+1+(te+1+tb),final,row,hAll,hFinalHalt,?_,?_,hBM,hBS,?_,hBMonic,hBDegree,?_,?_,?_,hBC,hBR,hBI,?_,?_,?_,?_,?_,?_⟩
  · have he : te+tb+2 ≤ (32*k+60+NLABalancedRecoveryExpReverseProgram.rootClock radix k)+
        (NLARootCirclePreparationExecution.preparationClock radix k+30)+2 := by omega
    have heR : ((te+tb+2:ℕ):ℝ) ≤ ((32*k+60+NLABalancedRecoveryExpReverseProgram.rootClock radix k)+
        (NLARootCirclePreparationExecution.preparationClock radix k+30)+2:ℕ) := by exact_mod_cast he
    have hEq : ((tl+1+(te+1+tb):ℕ):ℝ)=(tl:ℝ)+(te+tb+2:ℕ) := by push_cast;ring
    rw [hEq];exact add_le_add hLClock heR
  · change w.indices 32009=k
    exact (hBIdx 32009 (by decide) (by decide)).trans hVK
  · change w.indices 32003=w.indices 17;rw [hBArena,hBFront]
  · intro i hi;change readComplex w.memory (w.indices 16) i=_;rw [hBOut];exact hBWords i hi
  · intro roots hRootsEq j hj
    rw [rowModel_coeff m (u.indices 16) j u.memory hj]
    exact hLWords roots hRootsEq j hj
  · intro roots hRootsEq inside hIn hOut j hj
    rw [rowModel_coeff m (u.indices 16) j u.memory hj]
    exact hLAccuracy roots hRootsEq inside hIn hOut j hj
  · intro addr haddr;change w.memory addr=s.memory addr
    change addr<B ∨ w.indices 17 ≤ addr at haddr
    have hwaddr : addr<v.indices 17 ∨ NLARootCirclePreparationProgram.workspaceEnd radix k (v.indices 17) ≤ addr := by
      rcases haddr with hlo|hhi
      · exact Or.inl (lt_of_lt_of_le hlo (hRowFront.trans hExpFront))
      · exact Or.inr (by rw [←hBFront];exact hhi)
    rw [hBMem addr hwaddr]
    have hvaddr : addr<u.indices 17 ∨ NLABalancedRecoveryExpReverseProgram.workspaceEnd radix k (u.indices 17) ≤ addr := by
      rcases haddr with hlo|hhi
      · exact Or.inl (lt_of_lt_of_le hlo hRowFront)
      · exact Or.inr (by rw [←hEFront];exact hBackFront.trans hhi)
    rw [hEMem addr hvaddr]
    exact hLMem addr (by omega)
  · intro i hi hnot;change w.indices i=s.indices i
    obtain ⟨hDepth,hPower,hCrop,hICrop,hExp,hBack⟩:=private_frame_parts i hnot
    rw [hBIdx i (by omega) hBack,hEIdx i (by omega) hExp]
    exact hLIdx i hi hDepth hPower hCrop hICrop
  · intro i hi;change w.registers i=s.registers i
    rw [hBReal i hi,hEReal i (by omega),hLReal i (by omega)]

  · change B ≤ w.indices 16
    rw [hBOut]
    exact hRowFront.trans hExpFront
  · change w.indices 16+2*(k+1) ≤ w.indices 17
    rw [hBOut,hBFront]
    unfold NLARootCirclePreparationProgram.workspaceEnd
    have hMul : 2*(k+1) ≤ (10+67*radix)*(k+1) := Nat.mul_le_mul_right _ (by omega)
    omega
  · change w.indices 17≤circleEnd radix m k B
    rw [hBFront,hEFront,hLFront]
    exact afterInverseCircle_mono radix m k A (inverseEnd radix m B) hAUpper

section circle_pair
open NLABalancedRecoveryCirclePair
theorem circlePairProgram_correct (radix power m bits k source psrc B : ℕ)
    (hRadix : 2 ≤ radix) (hPower : 0<power) (hFixed : power=2) (hm : 2 ≤ m) (hk : k<m)
    (S p : ℂ[X]) (hS : S.Monic) (hDegree : S.natDegree=m)
    (hp : p.Monic) (hdp : p.natDegree=m)
    (sigma : ℝ) (hsigma : 0<sigma) (hGap : 1 ≤ (2:ℝ)^22*m*sigma)
    (hRoots : ∀ z,S.IsRoot z → ‖z‖ ≤ 1-sigma ∨ 1+sigma ≤ ‖z‖)
    (hSeparate : source+2*(m+1) ≤ B) (hpBefore : psrc+2*(m+1) ≤ B)
    (c : ℂ) (r : ℝ) (hr : 0<r)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 32000=m) (hK : s.indices 32009=k)
    (hBits : s.indices 32010=bits) (hSource : s.indices 32002=source) (hB : s.indices 32003=B)
    (hOriginal : s.indices 33302=psrc) (hC : centre s=c) (hR : radius s=r) (hI : inverse s=r⁻¹)
    (hWords : ∀ i<m+1,readComplex s.memory source i=S.coeff i)
    (hPW : ∀ i<m+1,readComplex s.memory psrc i=p.coeff i) :
    ∃ ticks final row,
      execute (pairProgram radix power) ticks s=some final ∧ Halted (pairProgram radix power) final ∧
      (ticks:ℝ) ≤ NLABalancedRecoveryLaurentExecution.laurentBudget radix power m bits+
        ((32*k+60+NLABalancedRecoveryExpReverseProgram.rootClock radix k)+
          (NLARootCirclePreparationExecution.preparationClock radix k+30)+3+
            NLABalancedRecoveryQuotientProgram.rootClock radix m k:ℕ) ∧
      final.indices 0=k ∧ final.indices 32009=k ∧ final.indices 32000=m ∧ final.indices 32002=source ∧
      final.indices 32040=final.indices 16 ∧ final.indices 32041=final.indices 17 ∧
      final.indices 32042=k+1 ∧ final.indices 32043=m-k+1 ∧
      final.indices 32044=final.indices 18 ∧ final.indices 32003=final.indices 18 ∧
      (innerModel k c r row).Monic ∧ (innerModel k c r row).natDegree=k ∧
      (p /ₘ innerModel k c r row).Monic ∧ (p /ₘ innerModel k c r row).natDegree=m-k ∧
      (∀ i<k+1,readComplex final.memory (final.indices 16) i=(innerModel k c r row).coeff i) ∧
      (∀ i<m-k+1,readComplex final.memory (final.indices 17) i=(p /ₘ innerModel k c r row).coeff i) ∧
      (∀ roots:Fin m→ℂ,S=NLABrentKungTraceFunctional.rootPolynomial roots →
        ∀ inside:Finset (Fin m),(∀ i∈inside,‖roots i‖ ≤ 1-sigma) →
          (∀ i∉inside,1+sigma ≤ ‖roots i‖) → ∀ j<m,
          ‖row.coeff j-∑ i,if i∈inside then roots i^j else 0‖ ≤
            (1/2:ℝ)^(NLABalancedCircleRecoveryPrecision.recoveryBits bits m)) ∧
      centre final=c ∧ radius final=r ∧ inverse final=r⁻¹ ∧
      B ≤ final.indices 16 ∧ final.indices 16+2*(k+1) ≤ final.indices 18 ∧
      (∀ x,x<B ∨ final.indices 18 ≤ x → final.memory x=s.memory x) ∧
      (∀ i,16020 ≤ i → i∉privateIndices → i∉NLABalancedRecoveryQuotientProgram.privateIndices →
        final.indices i=s.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=s.registers i) ∧
      final.indices 18 ≤ NLABalancedRecoveryQuotientProgram.workspaceEnd radix m k (circleEnd radix m k B) ∧
      final.indices 17≤final.indices 18 := by
  obtain ⟨tc,u,row,hCRun,hCHalt,hCClock,hUK,hUM,hUS,hUArena,hq,hqd,hUW,hExact,hAccuracy,
    hUC,hUR,hUI,hUMem,hUIdx,hUReal,hUOutLower,hUSep,hUUpper⟩:=
    NLABalancedRecoveryCircleFrontier.circleProgram_correct_with_span radix power m bits k source B
      hRadix hPower hFixed hm hk S hS hDegree sigma hsigma hGap hRoots hSeparate c r hr
      s hpc hM hK hBits hSource hB hC hR hI hWords
  have hBFront : B ≤ u.indices 17 := by omega
  have hUP : u.indices 33302=psrc := (hUIdx 33302 (by decide) (by decide)).trans hOriginal
  have hUPW : ∀ i<m+1,readComplex u.memory psrc i=p.coeff i := by
    intro i hi;unfold readComplex
    rw [hUMem (psrc+2*i) (Or.inl (by omega)),hUMem (psrc+2*i+1) (Or.inl (by omega))]
    exact hPW i hi
  obtain ⟨tq,v,hQRun,hQHalt,hQClock,hQ0,hQ16,hQ17,hQ18,hQ40,hQ41,hQ42,hQ43,hQ44,hQ03,hQMonic,hQDegree,hQF,hQG,hQMem,hQIdx,hQReal⟩:=
    NLABalancedRecoveryQuotientExecution.quotientProgram_correct radix m k psrc (u.indices 16) (u.indices 17)
      hRadix (le_of_lt hk) p (innerModel k c r row) hp hdp hq hqd (hpBefore.trans hBFront) hUSep
      {u with pc:=0} rfl hUM hUK hUP rfl rfl hUPW hUW
  have hRun:=execute_sequence (circleProgram radix power)
    (NLABalancedRecoveryQuotientProgram.quotientProgram radix) s u v tc tq hCRun hCHalt hQRun
  let final:=relocateState (circleProgram radix power).length v
  have hHalt:=halted_sequence (circleProgram radix power)
    (NLABalancedRecoveryQuotientProgram.quotientProgram radix) v hQHalt
  have hEnd : u.indices 17 ≤ v.indices 18 := by
    rw [hQ18];unfold NLABalancedRecoveryQuotientProgram.workspaceEnd NLABalancedRecoveryQuotientProgram.workBase
    omega
  refine ⟨tc+1+tq,final,row,hRun,hHalt,?_,hQ0,?_,?_,?_,?_,hQ41,hQ42,hQ43,hQ44,hQ03,
    hq,hqd,hQMonic,hQDegree,?_,hQG,hAccuracy,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hQClockR : (tq:ℝ) ≤ NLABalancedRecoveryQuotientProgram.rootClock radix m k := by exact_mod_cast hQClock
    push_cast at hCClock ⊢
    linarith only [hCClock,hQClockR]
  · exact (hQIdx 32009 (by decide) (by decide)).trans hUK
  · exact (hQIdx 32000 (by decide) (by decide)).trans hUM
  · exact (hQIdx 32002 (by decide) (by decide)).trans hUS
  · exact hQ40.trans hQ16.symm
  · intro i hi;change readComplex v.memory (v.indices 16) i=_;rw [hQ16];exact hQF i hi
  · change (⟨v.registers 6100,v.registers 6101⟩:ℂ)=c
    rw [hQReal 6100 (by decide),hQReal 6101 (by decide)];exact hUC
  · change v.registers 6102=r;rw [hQReal 6102 (by decide)];exact hUR
  · change v.registers 6103=r⁻¹;rw [hQReal 6103 (by decide)];exact hUI
  · change B ≤ v.indices 16;rw [hQ16];exact hUOutLower
  · change v.indices 16+2*(k+1) ≤ v.indices 18;rw [hQ16];exact hUSep.trans hEnd
  · intro x hx;change v.memory x=s.memory x
    change x<B ∨ v.indices 18 ≤ x at hx
    rw [hQMem x (by rw [←hQ18];exact Or.imp_left (fun h=>lt_of_lt_of_le h hBFront) hx)]
    exact hUMem x (by omega)
  · intro i hi hnC hnQ;change v.indices i=s.indices i
    rw [hQIdx i (by omega) hnQ,hUIdx i hi hnC]
  · intro i hi;change v.registers i=s.registers i
    rw [hQReal i (by omega),hUReal i hi]
  · change v.indices 18≤NLABalancedRecoveryQuotientProgram.workspaceEnd radix m k (circleEnd radix m k B)
    rw [hQ18]
    exact quotient_mono radix m k _ _ hUUpper
  · change v.indices 17≤v.indices 18
    rw [hQ17,hQ18]
    unfold NLABalancedRecoveryQuotientProgram.workspaceEnd
    have hmul:=Nat.mul_le_mul_right (NLABalancedRecoveryQuotientProgram.capacity m k)
      (show 2≤10+67*radix from by omega)
    omega

end circle_pair

section raw_circle
open NLABalancedRecoveryRawCircle NLARootCircleNormalizationMath
theorem rawProgram_correct (radix power m bits k psrc B : ℕ)
    (hRadix : 2 ≤ radix) (hPower : 0<power) (hFixed : power=2) (hm : 2 ≤ m) (hk : k<m)
    (p : ℂ[X]) (hp : p.Monic) (hdp : p.natDegree=m)
    (c : ℂ) (r sigma : ℝ) (hr : 0<r) (hsigma : 0<sigma)
    (hGap : 1 ≤ (2:ℝ)^22*m*sigma)
    (hRoots : ∀ z,(normalizedCircle m c r p).IsRoot z → ‖z‖ ≤ 1-sigma ∨ 1+sigma ≤ ‖z‖)
    (hpBefore : psrc+2*(m+1) ≤ B)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 32000=m) (hK : s.indices 32009=k)
    (hBits : s.indices 32010=bits) (hSource : s.indices 32002=psrc) (hB : s.indices 32003=B)
    (hOriginal : s.indices 33302=psrc) (hC : centre s=c) (hR : radius s=r)
    (hPW : ∀ i<m+1,readComplex s.memory psrc i=p.coeff i) :
    ∃ ticks final row,
      execute (rawProgram radix power) ticks s=some final ∧ Halted (rawProgram radix power) final ∧
      (ticks:ℝ) ≤ NLABalancedRecoveryLaurentExecution.laurentBudget radix power m bits+
        (NLARootCirclePreparationExecution.preparationClock radix m+
          (32*k+60+NLABalancedRecoveryExpReverseProgram.rootClock radix k)+
          (NLARootCirclePreparationExecution.preparationClock radix k+30)+4+
            NLABalancedRecoveryQuotientProgram.rootClock radix m k:ℕ) ∧
      final.indices 0=k ∧ final.indices 32009=k ∧ final.indices 32000=m ∧
      final.indices 32040=final.indices 16 ∧ final.indices 32041=final.indices 17 ∧
      final.indices 32042=k+1 ∧ final.indices 32043=m-k+1 ∧
      final.indices 32044=final.indices 18 ∧ final.indices 32003=final.indices 18 ∧
      (innerModel k c r row).Monic ∧ (innerModel k c r row).natDegree=k ∧
      (p /ₘ innerModel k c r row).Monic ∧ (p /ₘ innerModel k c r row).natDegree=m-k ∧
      (∀ i<k+1,readComplex final.memory (final.indices 16) i=(innerModel k c r row).coeff i) ∧
      (∀ i<m-k+1,readComplex final.memory (final.indices 17) i=(p /ₘ innerModel k c r row).coeff i) ∧
      (∀ roots:Fin m→ℂ,normalizedCircle m c r p=NLABrentKungTraceFunctional.rootPolynomial roots →
        ∀ inside:Finset (Fin m),(∀ i∈inside,‖roots i‖ ≤ 1-sigma) →
          (∀ i∉inside,1+sigma ≤ ‖roots i‖) → ∀ j<m,
          ‖row.coeff j-∑ i,if i∈inside then roots i^j else 0‖ ≤
            (1/2:ℝ)^(NLABalancedCircleRecoveryPrecision.recoveryBits bits m)) ∧
      centre final=c ∧ radius final=r ∧ inverse final=r⁻¹ ∧
      B ≤ final.indices 16 ∧ final.indices 16+2*(k+1) ≤ final.indices 18 ∧
      (∀ x,x<B ∨ final.indices 18 ≤ x → final.memory x=s.memory x) ∧
      (∀ i,16020 ≤ i → i∉NLARootCirclePreparationData.indexScratch →
        i∉privateIndices → i∉NLABalancedRecoveryQuotientProgram.privateIndices → final.indices i=s.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=s.registers i) ∧
      final.indices 18≤rawCircleEnd radix m k B ∧ final.indices 17≤final.indices 18 := by
  obtain ⟨tf,u,hFRun,hFHalt,hFPC,hFClock,O⟩:=
    NLARootCirclePreparationExecution.preparationProgram_correct radix m psrc B hRadix p c r hr
      hp hdp hpBefore s hpc hM hSource hB hC hR hPW
  let A:=NLARootCirclePreparationProgram.workspaceEnd radix m B
  have hBA : B ≤ A := by dsimp [A,NLARootCirclePreparationProgram.workspaceEnd];omega
  have hSeparate : B+2*(m+1) ≤ A := by
    dsimp [A,NLARootCirclePreparationProgram.workspaceEnd]
    have hMul : 2*(m+1) ≤ (10+67*radix)*(m+1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hUK : u.indices 32009=k := (O.index_frame 32009 (by decide) (by decide)).trans hK
  have hUBits : u.indices 32010=bits := (O.index_frame 32010 (by decide) (by decide)).trans hBits
  have hUP : u.indices 33302=psrc := (O.index_frame 33302 (by decide) (by decide)).trans hOriginal
  have hUC : centre u=c := by
    change (⟨u.registers 6100,u.registers 6101⟩:ℂ)=c
    rw [O.circle_frame 6100 (by simp),O.circle_frame 6101 (by simp)];exact hC
  have hUR : radius u=r := by
    change u.registers 6102=r;rw [O.circle_frame 6102 (by simp)];exact hR
  obtain ⟨tp,v,row,hPRun,hPHalt,hPClock,hP0,hPK,hPM,hPS,hP40,hP41,hP42,hP43,hP44,hP03,
    hMonic,hDegree,hQMonic,hQDegree,hFo,hGo,hAccuracy,hPCentre,hPRadius,hPInverse,hPOutLower,hPSep,hPMem,hPIdx,hPReal,hPUpper,hPOuter⟩:=
    NLABalancedRecoveryCircleFrontier.circlePairProgram_correct radix power m bits k B psrc A hRadix hPower hFixed hm hk
      (normalizedCircle m c r p) p O.normal_monic O.normal_degree hp hdp sigma hsigma hGap hRoots
      hSeparate (hpBefore.trans hBA) c r hr {u with pc:=0} rfl O.degree_arg hUK hUBits
      O.source_arg O.arena_arg hUP hUC hUR O.inverse_radius O.normal_words O.original_words
  have hRun:=execute_sequence (NLARootCirclePreparationProgram.preparationProgram radix)
    (NLABalancedRecoveryCirclePair.pairProgram radix power) s u v tf tp hFRun hFHalt hPRun
  let final:=relocateState (NLARootCirclePreparationProgram.preparationProgram radix).length v
  have hHalt:=halted_sequence (NLARootCirclePreparationProgram.preparationProgram radix)
    (NLABalancedRecoveryCirclePair.pairProgram radix power) v hPHalt
  have hEnd : A ≤ v.indices 18 := by omega
  refine ⟨tf+1+tp,final,row,hRun,hHalt,?_,hP0,hPK,hPM,hP40,hP41,hP42,hP43,hP44,hP03,
    hMonic,hDegree,hQMonic,hQDegree,hFo,hGo,hAccuracy,hPCentre,hPRadius,hPInverse,?_,hPSep,?_,?_,?_,?_,hPOuter⟩
  · have hFClockR : (tf:ℝ) ≤ NLARootCirclePreparationExecution.preparationClock radix m := by exact_mod_cast hFClock
    push_cast at hPClock ⊢
    linarith only [hPClock,hFClockR]
  · exact hBA.trans hPOutLower
  · intro x hx;change v.memory x=s.memory x
    change x<B ∨ v.indices 18 ≤ x at hx
    rw [hPMem x (by exact Or.imp_left (fun h=>lt_of_lt_of_le h hBA) hx)]
    exact O.memory_frame x (by change x<B ∨ A ≤ x;omega)
  · intro i hi hnF hnC hnQ;change v.indices i=s.indices i
    rw [hPIdx i hi hnC hnQ,O.index_frame i (by omega) hnF]
  · intro i hi;change v.registers i=s.registers i
    rw [hPReal i hi,O.real_frame i hi]
  · change v.indices 18≤rawCircleEnd radix m k B
    exact hPUpper

end raw_circle

section cluster_pair
open NLABalancedRecoveryClusterPair NLABrentKungTraceFunctional
theorem clusterPairProgram_correct (radix m k psrc B : ℕ) (hRadix : 2 ≤ radix) (hk : k ≤ m)
    (p : ℂ[X]) (hp : p.Monic) (hdp : p.natDegree=m)
    (hpBefore : psrc+2*(m+1) ≤ B) (c : ℂ)
    (s : MachineState) (hpc : s.pc=0) (hM : s.indices 32000=m)
    (hK : s.indices 32009=k) (hP : s.indices 33302=psrc)
    (hSource : s.indices 32002=psrc) (hB : s.indices 32003=B) (hC : centre s=c)
    (hPW : ∀ i<m+1,readComplex s.memory psrc i=p.coeff i) :
    ∃ ticks final,execute (pairProgram radix) ticks s=some final ∧ Halted (pairProgram radix) final ∧
      ticks ≤ NLARootCirclePreparationExecution.preparationClock radix k+8*(k+1)+48+
        NLABalancedRecoveryQuotientProgram.rootClock radix m k ∧
      final.indices 0=k ∧ final.indices 16=B+2*(k+1) ∧
      final.indices 32040=final.indices 16 ∧ final.indices 32041=final.indices 17 ∧
      final.indices 32042=k+1 ∧ final.indices 32043=m-k+1 ∧
      final.indices 32044=final.indices 18 ∧ final.indices 32003=final.indices 18 ∧
      final.indices 32000=m ∧ final.indices 32009=k ∧ final.indices 32002=psrc ∧
      (∀ i<k+1,readComplex final.memory (final.indices 16) i=((X-C c)^k).coeff i) ∧
      (∀ i<m-k+1,readComplex final.memory (final.indices 17) i=(p /ₘ ((X-C c)^k)).coeff i) ∧
      (p /ₘ ((X-C c)^k)).Monic ∧ (p /ₘ ((X-C c)^k)).natDegree=m-k ∧
      centre final=c ∧
      (∀ x,x<B ∨ final.indices 18 ≤ x → final.memory x=s.memory x) ∧
      (∀ i,3610 ≤ i → i∉NLABalancedRecoveryMonomialProgram.privateIndices →
        i∉NLABalancedRecoveryBackProgram.privateIndices →
        i∉NLABalancedRecoveryQuotientProgram.privateIndices → final.indices i=s.indices i) ∧
      (∀ i,6200 ≤ i → final.registers i=s.registers i) ∧
      final.indices 18=clusterEnd radix m k B ∧ final.indices 17≤final.indices 18 := by
  obtain ⟨tc,u,hCRun,hCHalt,hCClock,hUM,hUS,hUK,hUOut,hUFront,hUB,hUW,hq,hqd,hUC,hUMem,hUIdx,hUReal⟩:=
    NLABalancedRecoveryClusterExecution.clusterProgram_correct radix m psrc k B hRadix c s hpc hM hSource hK hB hC
  let A:=NLARootCirclePreparationProgram.workspaceEnd radix k (B+2*(k+1))
  have hBA : B ≤ A := by dsimp [A,NLARootCirclePreparationProgram.workspaceEnd];omega
  have hqBefore : B+2*(k+1)+2*(k+1) ≤ A := by
    dsimp [A,NLARootCirclePreparationProgram.workspaceEnd]
    have hMul : 2*(k+1) ≤ (10+67*radix)*(k+1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hUP : u.indices 33302=psrc := (hUIdx 33302 (by decide) (by decide) (by decide)).trans hP
  have hUPW : ∀ i<m+1,readComplex u.memory psrc i=p.coeff i := by
    intro i hi;unfold readComplex
    rw [hUMem (psrc+2*i) (Or.inl (by omega)),hUMem (psrc+2*i+1) (Or.inl (by omega))]
    exact hPW i hi
  obtain ⟨tq,v,hQRun,hQHalt,hQClock,hQ0,hQ16,hQ17,hQ18,hQ40,hQ41,hQ42,hQ43,hQ44,hQ03,hQMonic,hQDegree,hQF,hQG,hQMem,hQIdx,hQReal⟩:=
    NLABalancedRecoveryQuotientExecution.quotientProgram_correct radix m k psrc (B+2*(k+1)) A hRadix hk
      p ((X-C c)^k) hp hdp hq hqd (hpBefore.trans hBA) hqBefore
      {u with pc:=0} rfl hUM hUK hUP hUOut hUFront hUPW
      (by intro i hi;rw [←hUOut];exact hUW i hi)
  have hRun:=execute_sequence (NLABalancedRecoveryClusterExecution.clusterProgram radix)
    (NLABalancedRecoveryQuotientProgram.quotientProgram radix) s u v tc tq hCRun hCHalt hQRun
  let final:=relocateState (NLABalancedRecoveryClusterExecution.clusterProgram radix).length v
  have hHalt:=halted_sequence (NLABalancedRecoveryClusterExecution.clusterProgram radix)
    (NLABalancedRecoveryQuotientProgram.quotientProgram radix) v hQHalt
  have hEnd : A ≤ v.indices 18 := by
    rw [hQ18];unfold NLABalancedRecoveryQuotientProgram.workspaceEnd NLABalancedRecoveryQuotientProgram.workBase
    omega
  refine ⟨tc+1+tq,final,hRun,hHalt,by omega,hQ0,hQ16,?_,hQ41,hQ42,hQ43,hQ44,hQ03,?_,?_,?_,?_,hQG,hQMonic,hQDegree,?_,?_,?_,?_,?_,?_⟩
  · exact hQ40.trans hQ16.symm
  · exact (hQIdx 32000 (by decide) (by decide)).trans hUM
  · exact (hQIdx 32009 (by decide) (by decide)).trans hUK
  · exact (hQIdx 32002 (by decide) (by decide)).trans hUS
  · intro i hi;change readComplex v.memory (v.indices 16) i=_;rw [hQ16];exact hQF i hi
  · change (⟨v.registers 6100,v.registers 6101⟩:ℂ)=c
    rw [hQReal 6100 (by decide),hQReal 6101 (by decide)];exact hUC
  · intro x hx;change v.memory x=s.memory x
    change x<B ∨ v.indices 18 ≤ x at hx
    rw [hQMem x (by rw [←hQ18];exact Or.imp_left (fun h=>lt_of_lt_of_le h hBA) hx)]
    exact hUMem x (by rw [hUFront];omega)
  · intro i hi hnM hnB hnQ;change v.indices i=s.indices i
    rw [hQIdx i (by omega) hnQ,hUIdx i hi hnM hnB]
  · intro i hi;change v.registers i=s.registers i
    rw [hQReal i (by omega),hUReal i hi]
  · change v.indices 18=clusterEnd radix m k B
    exact hQ18
  · change v.indices 17≤v.indices 18
    rw [hQ17,hQ18]
    unfold NLABalancedRecoveryQuotientProgram.workspaceEnd
    have hmul:=Nat.mul_le_mul_right (NLABalancedRecoveryQuotientProgram.capacity m k)
      (show 2≤10+67*radix from by omega)
    omega

end cluster_pair

end NLABalancedRecoveryCircleFrontier
end
