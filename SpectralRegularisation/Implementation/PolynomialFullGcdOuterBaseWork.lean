module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterProbeInvariantWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterJoinWork

@[expose] public section

/-! Complete actual stopping branch: multiply the computed local weight and
join the computed half-transform with the retained global prefix. -/
noncomputable section
namespace NLAPolynomialFullGcdOuterBase
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdAlgebra NLAPolynomialFullGcdStep
open NLAPolynomialFullGcdOuterInvariant NLAPolynomialFullGcdOuterProbeInvariant
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAPolynomialFirstReturn (sequence sequence_execute)
open NLAPolynomialFullGcdOuterInitial NLAPolynomialFullGcdOuterJoin
open NLAResultantScalarFactorMachine (word)

def baseProgram (k : ℕ) : Program := sequence baseWeightProgram (mergeProgram k)

theorem baseProgram_correct (k size cut : ℕ) (hk : 2 ≤ k)
    (originalF originalG f g : Polynomial ℂ) (initial : MachineState) (hpc : initial.pc=0)
    (h : LoopInvariant originalF originalG size cut f g initial)
    (probe : ProbeOutput f g initial) (hStop : (halfPair f g).2=0) :
    let cap:=initial.indices 15000
    let front:=initial.indices 15014
    let target:=front+16*cap+8*((4+67*k)*cap)
    let finish:=front+24*cap+8*((4+67*k)*cap)
    let T:=partialTransform 0 originalF originalG
    let C:=(act T originalF originalG).1
    ∃ ticks final,execute (baseProgram k) ticks initial=some final ∧ Halted (baseProgram k) final ∧
      final.indices 15004=target ∧ final.indices 15005=cap ∧ final.indices 15014=finish ∧
      final.indices 15020=C.natDegree+1 ∧
      (∀ i < C.natDegree+1,readComplex final.memory (final.indices 15021) i=C.coeff i) ∧
      final.indices 15021+2*final.indices 15020 ≤ final.indices 15004 ∧ C≠0 ∧
      TransformWords final.memory target cap T ∧
      (∀ r < 4,(NLAPolynomialMatrixJoin.entry T r).degree < (cap : WithBot ℕ)) ∧
      word final 64 65=NLAPolynomialResultantPrefix.prefixWeight 0 originalF originalG ∧
      final.indices 15022=0 ∧ final.indices 15040=0 ∧
      (∀ x, x < front ∨ finish ≤ x → final.memory x=initial.memory x) ∧
      (∀ i, 15060 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i, 70 ≤ i → final.registers i=initial.registers i) ∧
      ticks ≤ 8*NLAToomRootExecution.rootClock k cap+228*cap+88*(2*cap-1)+684 := by
  obtain ⟨middle,ew,hw,weight,memoryW,indexW,registerW⟩:=baseWeightProgram_correct initial hpc
  have mi : middle.indices=initial.indices:=indexW
  have mm : middle.memory=initial.memory:=memoryW
  have bound : initial.indices 15025 ≤ initial.indices 15000 := by
    rw [h.capacity]
    have a:=probe.local_count
    have b:=current_effective_count h
    have c:=h.count_f
    omega
  have positive : 0 < initial.indices 15000 := by rw [h.capacity];have :=size_positive h;omega
  obtain ⟨tm,out,em,hm,baseO,countO,frontO,wordsO,memO,ixO,regO,costO⟩:=
    mergeProgram_correct k hk (halfTransform f g) (partialTransform cut originalF originalG)
      {middle with pc:=0} rfl (by simpa only [mi] using h.zero)
      (by simpa only [mi] using positive) (by simpa only [mi] using bound)
      (by simpa only [mi,h.capacity] using h.matrix_count)
      (by simpa only [mi] using probe.local_support) (by simpa only [mi] using h.matrix_support)
      (by simpa only [mi] using probe.local_before) (by simpa only [mi] using h.matrix_before)
      (by simpa only [mi,mm] using probe.local_words) (by simpa only [mi,mm] using h.matrix_words)
  simp only [mi,mm] at baseO countO frontO wordsO memO ixO costO
  have terminal:=NLAPolynomialFullGcdOuterPrefix.terminal_prefix cut originalF originalG f g
    (partialTransform cut originalF originalG) rfl h.pair hStop
  have first : (halfPair f g).1=(act (partialTransform 0 originalF originalG) originalF originalG).1 := by
    have a:=congrArg (fun T=>act T originalF originalG) terminal
    rw [act_compose,h.pair] at a
    exact congrArg Prod.fst a
  have cCount : out.indices 15020=initial.indices 15020 :=
    ixO _ (by decide) (by decide) (by decide) (by decide)
  have cBase : out.indices 15021=initial.indices 15021 :=
    ixO _ (by decide) (by decide) (by decide) (by decide)
  have flag : out.indices 15022=initial.indices 15022 :=
    ixO _ (by decide) (by decide) (by decide) (by decide)
  have all:=sequence_execute baseWeightProgram (mergeProgram k) 10 tm initial middle out ew hw em hm
  dsimp only
  refine ⟨10+1+tm,_,all.1,all.2,baseO,countO,frontO,?_,?_,?_,?_,?_,?_,?_,?_,?_,memO,?_,?_,?_⟩
  all_goals try simp only [relocateState]
  · rw [cCount,probe.first_count,first]
  · intro i hi
    rw [cBase]
    have hi' : i < (halfPair f g).1.natDegree+1 := by simpa only [first] using hi
    have w:=probe.first_words i hi'
    have transferred:=NLAPolynomialFullGcdNonbaseMemory.readComplex_transfer_below initial.memory out.memory
      (initial.indices 15021) (initial.indices 15020) (initial.indices 15014) probe.first_before
      (fun x hx=>memO x (Or.inl hx)) i (by simpa only [probe.first_count] using hi')
    simpa only [first] using transferred.trans w
  · rw [cBase,cCount,baseO]
    have a:=probe.first_before
    omega
  · exact NLAPolynomialHalfGcdLeading.partial_first_ne_zero 0 originalF originalG h.original_nonzero
  · simpa only [terminal] using wordsO
  · exact NLAPolynomialFullGcdOuterPrefix.prefix_support 0 originalF originalG h.original_order
      (initial.indices 15000) (by rw [h.capacity];have a:=h.original_size;omega)
  · change word out 64 65=_
    have same : word out 64 65=word middle 64 65 := by
      apply Complex.ext
      · exact regO 64 (by decide)
      · exact regO 65 (by decide)
    calc
      word out 64 65=word middle 64 65 := same
      _=word initial 64 65*word initial 48 49 := weight
      _=NLAPolynomialResultantPrefix.prefixWeight cut originalF originalG*
          NLAPolynomialResultantPrefix.prefixWeight ((f.natDegree+1)/2) f g := by rw [h.weight,probe.half_weight]
      _=NLAPolynomialResultantPrefix.prefixWeight 0 originalF originalG :=
        NLAPolynomialFullGcdOuterPrefix.terminal_weight cut originalF originalG f g
          (partialTransform cut originalF originalG) rfl h.pair hStop
  · rw [flag,probe.flag,hStop]
    simp
  · exact (ixO 15040 (by decide) (by decide) (by decide) (by decide)).trans h.zero
  · intro i hi
    exact ixO i (by omega) (by omega) (by omega) (by omega)
  · intro i hi
    exact (regO i (by omega)).trans (registerW i hi)
  · omega

end NLAPolynomialFullGcdOuterBase
end
