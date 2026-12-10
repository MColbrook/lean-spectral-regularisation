module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterDataWork

@[expose] public section

/-! Structured versions of the checked stage executions. Only ghost data and
frame packaging is added; the three finite kernels and their traces are reused. -/
noncomputable section
namespace NLAPolynomialFullGcdOuterStages
open DeterministicSpectralRegularisation Polynomial
open NLAPolynomialHalfGcdAlgebra NLAPolynomialFullGcdStep
open NLAPolynomialFullGcdOuterInvariant NLAPolynomialFullGcdOuterProbeInvariant
open NLAPolynomialFullGcdOuterData

theorem probe_boundary (power size cut : ℕ) (hPower : 0 < power)
    (originalF originalG f g : Polynomial ℂ) (initial : MachineState)
    (h : LoopInvariant originalF originalG size cut f g initial) :
    ∃ ticks final,execute (NLAPolynomialFullGcdOuterProbe.probeProgram power) ticks {initial with pc:=0}=some final ∧
      Halted (NLAPolynomialFullGcdOuterProbe.probeProgram power) final ∧
      LoopInvariant originalF originalG size cut f g final ∧ ProbeOutput f g final ∧
      Window initial final ∧ HighFrame initial final := by
  have h0:=NLAPolynomialFullGcdOuterPc.invariant_with_pc h 0
  obtain ⟨ticks,out,exec,halted,invariant,probe,grows,mem,ix,reg,cost⟩:=
    probe_preserves_invariant power size cut hPower originalF originalG f g {initial with pc:=0} rfl h0
  exact ⟨ticks,out,exec,halted,invariant,probe,⟨grows,mem⟩,⟨ix,fun i hi=>reg i (by omega)⟩⟩

theorem base_boundary (k size cut : ℕ) (hk : 2 ≤ k)
    (originalF originalG f g : Polynomial ℂ) (initial : MachineState)
    (h : LoopInvariant originalF originalG size cut f g initial)
    (probe : ProbeOutput f g initial) (hStop : (halfPair f g).2=0) :
    ∃ ticks final,execute (NLAPolynomialFullGcdOuterBase.baseProgram k) ticks {initial with pc:=0}=some final ∧
      Halted (NLAPolynomialFullGcdOuterBase.baseProgram k) final ∧
      Finished originalF originalG size final ∧ Window initial final ∧ HighFrame initial final := by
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
  refine ⟨ticks,out,exec,halted,finished,⟨grows,?_⟩,⟨ix,reg⟩⟩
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
      final.indices 15022=initial.indices 15022 ∧ Window initial final ∧ HighFrame initial final := by
  have h0:=NLAPolynomialFullGcdOuterPc.invariant_with_pc h 0
  obtain ⟨ticks,out,exec,halted,invariant,grows,count,flag,mem,ix,reg,cost⟩:=
    NLAPolynomialFullGcdOuterPositive.positiveProgram_correct power size cut hPower originalF originalG f g
      {initial with pc:=0} rfl h0 hD
  exact ⟨ticks,out,exec,halted,invariant,flag,⟨grows,mem⟩,⟨ix,reg⟩⟩

end NLAPolynomialFullGcdOuterStages
end
