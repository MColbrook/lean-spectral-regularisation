module

public import SpectralRegularisation.Implementation.BalancedRecoveryCirclePairWork

@[expose] public section

/-! Original polynomial words to both original-coordinate factors. Forward
normalization, recovery and monic quotient are all executions of fixed code. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryRawCircle
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABalancedRecoveryStageSequence NLABalancedRecoveryCircleProgram
  NLABalancedRecoveryAffineCache NLARootCircleNormalizationMath
open scoped BigOperators

def rawProgram (radix power : ℕ) : Program :=
  sequenceProgram (NLARootCirclePreparationProgram.preparationProgram radix)
    (NLABalancedRecoveryCirclePair.pairProgram radix power)

theorem rawProgram_correct (radix power m bits k psrc B : ℕ)
    (hRadix : 2 ≤ radix) (hPower : 0<power) (hm : 2 ≤ m) (hk : k<m)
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
      (∀ i,6200 ≤ i → final.registers i=s.registers i) := by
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
    hMonic,hDegree,hQMonic,hQDegree,hFo,hGo,hAccuracy,hPCentre,hPRadius,hPInverse,hPOutLower,hPSep,hPMem,hPIdx,hPReal⟩:=
    NLABalancedRecoveryCirclePair.pairProgram_correct radix power m bits k B psrc A hRadix hPower hm hk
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
    hMonic,hDegree,hQMonic,hQDegree,hFo,hGo,hAccuracy,hPCentre,hPRadius,hPInverse,?_,hPSep,?_,?_,?_⟩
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

end NLABalancedRecoveryRawCircle
end
