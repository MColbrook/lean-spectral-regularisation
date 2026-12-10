module

public import SpectralRegularisation.Implementation.BalancedRecoveryCircleExecutionWork

@[expose] public section

/-! All denominator, inverse, row, finite-exp and BACK traces are derived.
The remaining original-p quotient is a separate executed client. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryCircleSpan
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABalancedRecoveryStageSequence NLABalancedRecoveryCircleProgram
  NLABalancedRecoveryAffineCache
open scoped BigOperators

theorem circleProgram_correct_with_span (radix power m bits k source B : ℕ)
    (hRadix : 2 ≤ radix) (hPower : 0<power) (hm : 2 ≤ m) (hk : k<m)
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
      B ≤ final.indices 16 ∧ final.indices 16+2*(k+1) ≤ final.indices 17 := by
  obtain ⟨tl,u,A,hLRun,hLHalt,hBA,hLCount,hLOut,hLFront,hLWords,hLAccuracy,hOriginal,
    hLK,hLN,hLBits,hLMem,hLIdx,hLReal,hLClock⟩:=
    NLABalancedRecoveryLaurentAccuracy.laurentProgram_with_accuracy radix power m bits source B
      hRadix hPower hm S hS hDegree sigma hsigma hGap hRoots hSeparate s hpc hM hBits hSource hB hWords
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
  refine ⟨tl+1+(te+1+tb),final,row,hAll,hFinalHalt,?_,?_,hBM,hBS,?_,hBMonic,hBDegree,?_,?_,?_,hBC,hBR,hBI,?_,?_,?_,?_,?_⟩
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

end NLABalancedRecoveryCircleSpan
end
