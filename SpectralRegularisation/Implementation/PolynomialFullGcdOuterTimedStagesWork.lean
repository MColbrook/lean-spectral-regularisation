module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterClockBudgetWork

@[expose] public section

/-! Structured versions of the checked stage executions. Only ghost data and
frame packaging is added; the three finite kernels and their traces are reused. -/
noncomputable section
namespace NLAPolynomialFullGcdOuterTimedStages
open DeterministicSpectralRegularisation Polynomial
open NLAPolynomialHalfGcdAlgebra NLAPolynomialFullGcdStep
open NLAPolynomialFullGcdOuterInvariant NLAPolynomialFullGcdOuterProbeInvariant
open NLAPolynomialFullGcdOuterData
open NLAPolynomialFullGcdOuterClockBudget NLAPolynomialFullGcdHalfRoundRate NLAPolynomialHalfGcdProductGrowth

theorem probe_boundary (power size cut : ℕ) (hPower : 0 < power)
    (originalF originalG f g : Polynomial ℂ) (initial : MachineState)
    (h : LoopInvariant originalF originalG size cut f g initial) :
    ∃ ticks final,execute (NLAPolynomialFullGcdOuterProbe.probeProgram power) ticks {initial with pc:=0}=some final ∧
      Halted (NLAPolynomialFullGcdOuterProbe.probeProgram power) final ∧
      LoopInvariant originalF originalG size cut f g final ∧ ProbeOutput f g final ∧
      Window initial final ∧ HighFrame initial final ∧ (ticks:ℝ) ≤ halfBudget power size+13 := by
  have h0:=NLAPolynomialFullGcdOuterPc.invariant_with_pc h 0
  obtain ⟨ticks,out,exec,halted,invariant,probe,grows,mem,ix,reg,cost⟩:=
    probe_preserves_invariant power size cut hPower originalF originalG f g {initial with pc:=0} rfl h0
  have rawBound : initial.indices 15010+initial.indices 15011 ≤ 2*size := by
    have hf:=h.count_f;have hg:=h.count_g;omega
  have rate:=half_rate_le power size _ rawBound
  have timed : (ticks:ℝ) ≤ halfBudget power size+13 := by linarith only [cost,rate]
  exact ⟨ticks,out,exec,halted,invariant,probe,⟨grows,mem⟩,⟨ix,fun i hi=>reg i (by omega)⟩,timed⟩

theorem base_boundary (power k size cut : ℕ) (hPower : 0 < power) (hk : 2 ≤ k) (hK : k=2^power)
    (originalF originalG f g : Polynomial ℂ) (initial : MachineState)
    (h : LoopInvariant originalF originalG size cut f g initial)
    (probe : ProbeOutput f g initial) (hStop : (halfPair f g).2=0) :
    ∃ ticks final,execute (NLAPolynomialFullGcdOuterBase.baseProgram k) ticks {initial with pc:=0}=some final ∧
      Halted (NLAPolynomialFullGcdOuterBase.baseProgram k) final ∧
      Finished originalF originalG size final ∧ Window initial final ∧ HighFrame initial final ∧ (ticks:ℝ) ≤ joinBudget power size+11 := by
  have h0:=NLAPolynomialFullGcdOuterPc.invariant_with_pc h 0
  have p0 : ProbeOutput f g {initial with pc:=0} := by
    rcases probe with ⟨a,b,c,d,e,f1,g1,h1,i,j⟩
    exact ⟨a,b,c,d,e,f1,g1,h1,i,j⟩
  obtain ⟨ticks,out,exec,halted,baseO,countO,frontO,cCount,cWords,beforeC,nonzeroC,tWords,tSupport,
    weight,flag,zero,mem,ix,reg,cost⟩:=
    NLAPolynomialFullGcdOuterBase.baseProgram_correct k size cut hk originalF originalG f g
      {initial with pc:=0} rfl h0 p0 hStop
  have finished : Finished originalF originalG size out := by
    refine ⟨nonzeroC,cCount,cWords,beforeC,?_,?_,?_,?_,weight,flag,zero⟩
    · exact countO.trans h.capacity
    · rw [baseO,countO,frontO]
      omega
    · rw [baseO,countO]
      exact tWords
    · rw [countO]
      exact tSupport
  have grows : initial.indices 15014 ≤ out.indices 15014 := by
    rw [frontO]
    change initial.indices 15014 ≤ initial.indices 15014+24*initial.indices 15000+
      8*((4+67*k)*initial.indices 15000)
    omega
  have hs : 0 < size := by have hsize:=h.original_size;omega
  have castCost : (ticks:ℝ) ≤ ((8*NLAToomRootExecution.rootClock k (initial.indices 15000)+
      228*initial.indices 15000+88*(2*initial.indices 15000-1)+684:ℕ):ℝ) := by exact_mod_cast cost
  rw [h.capacity,hK] at castCost
  have timed:=castCost.trans (base_rate_le power size hPower hs)
  refine ⟨ticks,out,exec,halted,finished,⟨grows,?_⟩,⟨ix,reg⟩,timed⟩
  intro x hx
  apply mem x
  simpa only [frontO] using hx

theorem positive_boundary (power size cut : ℕ) (hPower : 0 < power)
    (originalF originalG f g : Polynomial ℂ) (initial : MachineState)
    (h : LoopInvariant originalF originalG size cut f g initial) (hD : (halfPair f g).2≠0) :
    ∃ ticks final,execute (NLAPolynomialFullGcdOuterPositive.positiveProgram power) ticks {initial with pc:=0}=some final ∧
      Halted (NLAPolynomialFullGcdOuterPositive.positiveProgram power) final ∧
      LoopInvariant originalF originalG size (halfPair f g).2.natDegree
        (halfPair f g).2 ((halfPair f g).1%(halfPair f g).2) final ∧
      final.indices 15022=initial.indices 15022 ∧ Window initial final ∧ HighFrame initial final ∧
      (ticks:ℝ) ≤ halfBudget power size+nonbaseBudget power size+joinBudget power size+18 := by
  have h0:=NLAPolynomialFullGcdOuterPc.invariant_with_pc h 0
  obtain ⟨ticks,out,exec,halted,invariant,grows,count,flag,mem,ix,reg,cost⟩:=
    NLAPolynomialFullGcdOuterPositive.positiveProgram_correct power size cut hPower originalF originalG f g
      {initial with pc:=0} rfl h0 hD
  have hs : 0 < size := by have hsize:=h.original_size;omega
  have rawBound : initial.indices 15010+initial.indices 15011 ≤ 2*size := by
    have hf:=h.count_f;have hg:=h.count_g;omega
  have hfCount : f.natDegree < initial.indices 15010 := by
    have hf:=h.degree_f
    rw [Polynomial.degree_eq_natDegree h.nonzero] at hf
    exact WithBot.coe_lt_coe.mp hf
  have nonzeroC:=half_first_nonzero f g h.nonzero
  have cDegree:=(NLAPolynomialFullGcdHalfPair.half_pair_degrees f g h.degree_order).1
  rw [Polynomial.degree_eq_natDegree nonzeroC] at cDegree
  have cNat : (halfPair f g).1.natDegree < f.natDegree+1 := WithBot.coe_lt_coe.mp cDegree
  have cCount : (halfPair f g).1.natDegree+1 ≤ size := by have hf:=h.count_f;omega
  have order:=NLAPolynomialFullGcdHalfPair.half_pair_order f g
  have hHalf:=half_rate_le power size _ rawBound
  have hNonbase:=nonbase_rate_le power size _ ((halfPair f g).1.natDegree+1)
    ((halfPair f g).2.natDegree+1) hPower hs rawBound (by omega) (by omega) cCount
  have hJoin : ((8*NLAToomRootExecution.rootClock (2^power) (initial.indices 15000)+
      228*initial.indices 15000+88*(2*initial.indices 15000-1)+673:ℕ):ℝ) ≤ joinBudget power size := by
    simpa only [h.capacity] using join_rate_le power size hPower hs
  have timed : (ticks:ℝ) ≤ halfBudget power size+nonbaseBudget power size+joinBudget power size+18 := by
    linarith only [cost,hHalf,hNonbase,hJoin]
  exact ⟨ticks,out,exec,halted,invariant,flag,⟨grows,mem⟩,⟨ix,reg⟩,timed⟩

end NLAPolynomialFullGcdOuterTimedStages
end
