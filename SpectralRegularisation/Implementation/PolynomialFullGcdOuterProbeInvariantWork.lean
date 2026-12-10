module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterProbeWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterFrameWork

@[expose] public section

/-! Actual probe execution preserves the canonical global invariant while
producing all local data used by the two genuine branches. -/
noncomputable section
namespace NLAPolynomialFullGcdOuterProbeInvariant
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdAlgebra NLAPolynomialFullGcdStep
open NLAPolynomialFullGcdOuterInvariant NLAPolynomialFullGcdOuterProbe
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAPolynomialFullGcdHalfRoundRate NLAPolynomialHalfGcdProductGrowth
open NLAResultantScalarFactorMachine (word)

structure ProbeOutput (f g : Polynomial ℂ) (s : MachineState) : Prop where
 first_count : s.indices 15020=(halfPair f g).1.natDegree+1
 first_words : ∀ i < (halfPair f g).1.natDegree+1,
   readComplex s.memory (s.indices 15021) i=(halfPair f g).1.coeff i
 first_before : s.indices 15021+2*s.indices 15020 ≤ s.indices 15014
 flag : s.indices 15022=(if (halfPair f g).2=0 then 0 else (halfPair f g).2.natDegree+1)
 local_positive : 0 < s.indices 15025
 local_count : s.indices 15025 ≤ f.natDegree+1
 local_before : s.indices 15024+8*s.indices 15025 ≤ s.indices 15014
 local_words : TransformWords s.memory (s.indices 15024) (s.indices 15025) (halfTransform f g)
 local_support : ∀ r < 4,(NLAPolynomialMatrixJoin.entry (halfTransform f g) r).degree <
   (s.indices 15025 : WithBot ℕ)
 half_weight : word s 48 49=NLAPolynomialResultantPrefix.prefixWeight ((f.natDegree+1)/2) f g

theorem probe_preserves_invariant (power size cut : ℕ) (hPower : 0 < power)
    (originalF originalG f g : Polynomial ℂ) (initial : MachineState) (hpc : initial.pc=0)
    (h : LoopInvariant originalF originalG size cut f g initial) :
    ∃ ticks final,execute (probeProgram power) ticks initial=some final ∧ Halted (probeProgram power) final ∧
      LoopInvariant originalF originalG size cut f g final ∧ ProbeOutput f g final ∧
      initial.indices 15014 ≤ final.indices 15014 ∧
      (∀ x, x < initial.indices 15014 ∨ final.indices 15014 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i, 15060 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i, 54 ≤ i → final.registers i=initial.registers i) ∧
      (ticks : ℝ) ≤ halfRoundRateConstant power*
        ((Nat.clog 2 (initial.indices 15010+initial.indices 15011+1) : ℝ)+1)^2*
        ((initial.indices 15010+initial.indices 15011 : ℕ) : ℝ)^exponent power+13 := by
  obtain ⟨tp,v,ep,hp,cCount,cBound,cBase,flag,flagBound,front,tPos,tLE,tBefore,
    cWords,tWords,tSupport,halfWeight,globalEq,mem,ix,re,cost⟩:=
    probeProgram_correct power (initial.indices 15010) (initial.indices 15011)
      (initial.indices 15012) (initial.indices 15013) (initial.indices 15014) hPower f g
      h.degree_f h.degree_g h.nonzero h.degree_order initial hpc h.zero rfl rfl rfl rfl rfl
      h.f_before h.g_before h.f_words h.g_words
  have grows : initial.indices 15014 ≤ v.indices 15014 := by rw [front];omega
  have indices : ∀ i ∈ ([15000,15001,15004,15005,15010,15011,15012,15013,15040] : List ℕ),
      v.indices i=initial.indices i := by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact ix _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have invariant:=NLAPolynomialFullGcdOuterFrame.LoopInvariant.reframe h indices grows
    (fun x hx=>mem x (Or.inl hx)) globalEq
  refine ⟨tp,v,ep,hp,invariant,?_,grows,mem,?_,re,cost⟩
  · refine ⟨cCount,cWords,?_,flag,tPos,tLE,?_,tWords,tSupport,halfWeight⟩
    · have stride:=NLAPolynomialMatrixJoin.stride_ge (2^power) (f.natDegree+1)
      rw [cBase,front]
      omega
    · rw [front]
      omega
  · intro i hi
    exact ix i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end NLAPolynomialFullGcdOuterProbeInvariant
end
