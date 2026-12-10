module

public import SpectralRegularisation.Implementation.BalancedRecoveryCircleSpanWork
public import SpectralRegularisation.Implementation.BalancedRecoveryQuotientExecutionWork

@[expose] public section

/-! The executed circle factor is followed by actual original-p monic division.
The normalized S and original p arrays are local inputs here; raw preparation is
composed by the separate ordinary-entry wrapper. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryCirclePair
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLABalancedRecoveryStageSequence NLABalancedRecoveryCircleProgram
  NLABalancedRecoveryAffineCache
open scoped BigOperators

def pairProgram (radix power : ℕ) : Program :=
  sequenceProgram (circleProgram radix power)
    (NLABalancedRecoveryQuotientProgram.quotientProgram radix)

theorem pairProgram_correct (radix power m bits k source psrc B : ℕ)
    (hRadix : 2 ≤ radix) (hPower : 0<power) (hm : 2 ≤ m) (hk : k<m)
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
      (∀ i,6200 ≤ i → final.registers i=s.registers i) := by
  obtain ⟨tc,u,row,hCRun,hCHalt,hCClock,hUK,hUM,hUS,hUArena,hq,hqd,hUW,hExact,hAccuracy,
    hUC,hUR,hUI,hUMem,hUIdx,hUReal,hUOutLower,hUSep⟩:=
    NLABalancedRecoveryCircleSpan.circleProgram_correct_with_span radix power m bits k source B
      hRadix hPower hm hk S hS hDegree sigma hsigma hGap hRoots hSeparate c r hr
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
    hq,hqd,hQMonic,hQDegree,?_,hQG,hAccuracy,?_,?_,?_,?_,?_,?_,?_,?_⟩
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

end NLABalancedRecoveryCirclePair
end
