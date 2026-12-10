module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterContinueWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterJoinWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterInvariantWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterPcWork

@[expose] public section

/-! Complete positive outer round and its canonical-prefix invariant. Every
local transform and division is computed; the global crop support is derived
from the canonical-prefix identity, never supplied as a result certificate. -/
noncomputable section
namespace NLAPolynomialFullGcdOuterPositive
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdAlgebra NLAPolynomialFullGcdStep
open NLAPolynomialFullGcdOuterInvariant NLAPolynomialFullGcdOuterContinue
open NLAPolynomialFullGcdOuterJoin NLAPolynomialFullGcdNonbaseMemory
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAResultantScalarFactorMachine (word)
open NLAPolynomialFullGcdHalfRoundRate NLAPolynomialHalfGcdProductGrowth

def positiveProgram (power : ℕ) : Program := sequence (continueProgram power) (mergeProgram (2^power))

theorem positiveProgram_correct (power size cut : ℕ) (hPower : 0 < power)
    (originalF originalG f g : Polynomial ℂ) (initial : MachineState) (hpc : initial.pc=0)
    (h : LoopInvariant originalF originalG size cut f g initial) (hD : (halfPair f g).2≠0) :
    let C:=(halfPair f g).1
    let D:=(halfPair f g).2
    let cap:=initial.indices 15000
    let raw:=initial.indices 15010+initial.indices 15011
    ∃ ticks final,execute (positiveProgram power) ticks initial=some final ∧ Halted (positiveProgram power) final ∧
      LoopInvariant originalF originalG size D.natDegree D (C%D) final ∧
      initial.indices 15014 ≤ final.indices 15014 ∧
      final.indices 15005=cap ∧ final.indices 15022=initial.indices 15022 ∧
      (∀ x, x < initial.indices 15014 ∨ final.indices 15014 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i, 15060 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i, 70 ≤ i → final.registers i=initial.registers i) ∧
      (ticks : ℝ) ≤ halfRoundRateConstant power*((Nat.clog 2 (raw+1) : ℝ)+1)^2*
        ((raw : ℕ) : ℝ)^exponent power+
        (NLAPolynomialFullGcdNonbaseProgram.nonbaseClock (2^power) raw (C.natDegree+1) (D.natDegree+1) : ℝ)+
        ((8*NLAToomRootExecution.rootClock (2^power) cap+228*cap+88*(2*cap-1)+673 : ℕ) : ℝ)+18 := by
  obtain ⟨tc,middle,ec,hc,nC,mC,bnC,bmC,growsC,fBeforeC,gBeforeC,tBeforeC,tCountC,
    fWordsC,gWordsC,tWordsC,tSupportC,weightC,memC,ixC,regC,costC⟩:=
    continueProgram_correct power (initial.indices 15010) (initial.indices 15011)
      (initial.indices 15012) (initial.indices 15013) (initial.indices 15014) hPower f g
      h.degree_f h.degree_g h.nonzero h.degree_order hD initial hpc h.zero rfl rfl rfl rfl rfl
      h.f_before h.g_before h.f_words h.g_words
  have kept (i : ℕ) (hi : i ∈ ([15000,15001,15004,15005,15022,15040] : List ℕ)) :
      middle.indices i=initial.indices i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact ixC _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have capC:=kept 15000 (by simp)
  have sizeC:=kept 15001 (by simp)
  have rBaseC:=kept 15004 (by simp)
  have rCountC:=kept 15005 (by simp)
  have flagC:=kept 15022 (by simp)
  have zeroC:=kept 15040 (by simp)
  have rBeforeC : middle.indices 15004+8*middle.indices 15005 ≤ middle.indices 15014 := by
    rw [rBaseC,rCountC]
    exact h.matrix_before.trans growsC
  have rWordsC : TransformWords middle.memory (middle.indices 15004) (middle.indices 15005)
      (partialTransform cut originalF originalG) := by
    rw [rBaseC,rCountC]
    exact transformWords_transfer_below initial.memory middle.memory (initial.indices 15004)
      (initial.indices 15005) (initial.indices 15014) _ h.matrix_before
      (fun x hx=>memC x (Or.inl hx)) h.matrix_words
  have rSupportC : ∀ r < 4,(NLAPolynomialMatrixJoin.entry (partialTransform cut originalF originalG) r).degree <
      (middle.indices 15005 : WithBot ℕ) := by simpa only [rCountC] using h.matrix_support
  have countS : middle.indices 15025 ≤ middle.indices 15000 := by
    rw [tCountC,capC,h.capacity]
    have a:=h.count_f;have b:=h.count_g;omega
  have hk : 2 ≤ 2^power := by
    obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hPower)
    rw [pow_succ]
    have : 0 < 2^r := by positivity
    omega
  obtain ⟨tm,out,em,hm,baseO,countO,frontO,wordsO,memO,ixO,regO,costO⟩:=
    mergeProgram_correct (2^power) hk (continuedTransform f g) (partialTransform cut originalF originalG)
      {middle with pc:=0} rfl (zeroC.trans h.zero)
      (by rw [capC,h.capacity];have :=size_positive h;omega) countS
      (by rw [rCountC,capC,h.capacity];exact h.matrix_count)
      tSupportC rSupportC (le_of_eq tBeforeC) rBeforeC tWordsC rWordsC
  have capO : out.indices 15000=initial.indices 15000 :=
    (ixO _ (by decide) (by decide) (by decide) (by decide)).trans capC
  have sizeO : out.indices 15001=size :=
    (ixO _ (by decide) (by decide) (by decide) (by decide)).trans (sizeC.trans h.saved_size)
  have nO : out.indices 15010=middle.indices 15010 := ixO _ (by decide) (by decide) (by decide) (by decide)
  have mO : out.indices 15011=middle.indices 15011 := ixO _ (by decide) (by decide) (by decide) (by decide)
  have fO : out.indices 15012=middle.indices 15012 := ixO _ (by decide) (by decide) (by decide) (by decide)
  have gO : out.indices 15013=middle.indices 15013 := ixO _ (by decide) (by decide) (by decide) (by decide)
  have flagO : out.indices 15022=initial.indices 15022 :=
    (ixO _ (by decide) (by decide) (by decide) (by decide)).trans flagC
  have zeroO : out.indices 15040=0 :=
    (ixO _ (by decide) (by decide) (by decide) (by decide)).trans (zeroC.trans h.zero)
  have growsO : middle.indices 15014 ≤ out.indices 15014 := by
    rw [frontO]
    change middle.indices 15014 ≤ middle.indices 15014+24*middle.indices 15000+8*((4+67*2^power)*middle.indices 15000)
    omega
  have canonical:=NLAPolynomialFullGcdPrefixBridge.continuedTransform_global_prefix cut originalF originalG f g
    (partialTransform cut originalF originalG) rfl h.pair h.degree_cut hD
  have pairEq:=NLAPolynomialFullGcdOuterPrefix.continued_pair_global cut originalF originalG f g
    (partialTransform cut originalF originalG) rfl h.pair h.degree_cut hD
  have weightMiddle : word middle 64 65=NLAPolynomialResultantPrefix.prefixWeight
      (halfPair f g).2.natDegree originalF originalG := by
    have transported:=NLAPolynomialFullGcdPrefixBridge.continued_weight_global_prefix cut originalF originalG f g
      (partialTransform cut originalF originalG) rfl h.pair h.degree_cut hD
    rw [weightC,h.weight]
    rw [transported]
    ring
  have weightOut : word out 64 65=word middle 64 65 := by
    apply Complex.ext
    · exact regO 64 (by decide)
    · exact regO 65 (by decide)
  have invariant : LoopInvariant originalF originalG size (halfPair f g).2.natDegree
      (halfPair f g).2 ((halfPair f g).1%(halfPair f g).2) out := by
    refine ⟨h.original_nonzero,h.original_order,h.original_size,hD,
      continued_degree_order f g hD,le_rfl,?_,zeroO,capO.trans h.capacity,sizeO,
      ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,weightOut.trans weightMiddle⟩
    · simpa only [canonical,continuedPair] using pairEq.1
    · rw [nO]
      have a:=current_effective_count h
      have b:=h.count_f
      omega
    · rw [mO]
      have a:=current_effective_count h
      have b:=h.count_f
      omega
    · rw [nO,nC]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self (halfPair f g).2.natDegree)
    · rw [mO,mC]
      have a:=NLAPolynomialHalfGcdBounds.remainder_natDegree_le_divisor (halfPair f g).1 (halfPair f g).2 hD
      have b:=NLAPolynomialFullGcdHalfPair.half_pair_order f g
      exact degree_le_natDegree.trans_lt (by exact_mod_cast
        (show ((halfPair f g).1%(halfPair f g).2).natDegree < (halfPair f g).1.natDegree+1 by omega))
    · rw [fO,nO]
      exact fBeforeC.trans growsO
    · rw [gO,mO]
      exact gBeforeC.trans growsO
    · intro i hi
      rw [fO]
      have hi' : i < middle.indices 15010 := by simpa only [nO] using hi
      have transferred:=readComplex_transfer_below middle.memory out.memory (middle.indices 15012)
        (middle.indices 15010) (middle.indices 15014) fBeforeC (fun x hx=>memO x (Or.inl hx)) i hi'
      exact transferred.trans (fWordsC i (by simpa only [nC] using hi'))
    · intro i hi
      rw [gO]
      have hi' : i < middle.indices 15011 := by simpa only [mO] using hi
      have transferred:=readComplex_transfer_below middle.memory out.memory (middle.indices 15013)
        (middle.indices 15011) (middle.indices 15014) gBeforeC (fun x hx=>memO x (Or.inl hx)) i hi'
      exact transferred.trans (gWordsC i (by simpa only [mC] using hi'))
    · rw [countO,capC,h.capacity]
    · rw [baseO,countO,frontO]
      omega
    · rw [baseO,countO]
      simpa only [canonical] using wordsO
    · rw [countO]
      exact NLAPolynomialFullGcdOuterPrefix.prefix_support _ originalF originalG h.original_order
        (middle.indices 15000) (by rw [capC,h.capacity];have a:=h.original_size;omega)
  have all:=sequence_execute (continueProgram power) (mergeProgram (2^power)) tc tm initial middle out ec hc em hm
  dsimp only
  refine ⟨tc+1+tm,_,all.1,all.2,NLAPolynomialFullGcdOuterPc.invariant_relocate invariant _,growsC.trans growsO,?_,flagO,?_,?_,?_,?_⟩
  all_goals try simp only [relocateState]
  · exact countO.trans capC
  · intro x hx
    have before : x < middle.indices 15014 ∨ out.indices 15014 ≤ x := by omega
    have earlier : x < initial.indices 15014 ∨ middle.indices 15014 ≤ x := by omega
    exact (memO x (by simpa only [frontO] using before)).trans (memC x earlier)
  · intro i hi
    exact (ixO i (by omega) (by omega) (by omega) (by omega)).trans
      (ixC i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  · intro i hi
    exact (regO i (by omega)).trans (regC i hi)
  · have clock : (tm : ℝ) ≤ (8*NLAToomRootExecution.rootClock (2^power) (initial.indices 15000)+
        228*initial.indices 15000+88*(2*initial.indices 15000-1)+673 : ℕ) := by
      rw [capC] at costO
      exact_mod_cast costO
    norm_num only [Nat.cast_add,Nat.cast_ofNat] at costC clock ⊢
    linarith

end NLAPolynomialFullGcdOuterPositive
end
