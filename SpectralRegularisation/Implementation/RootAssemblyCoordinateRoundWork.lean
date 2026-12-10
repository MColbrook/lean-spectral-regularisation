module


public import SpectralRegularisation.Implementation.RootAssemblyCoordinateWriteColumnsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyCoordinateRound
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramParameters
  NLARootSeedPhysicalGramVector NLARootSeedPhysicalGramMath NLARootSeedGramSchmidt
  NLARootSeedPhysicalGramNormalize NLARootAssemblyCoordinateUpdate NLARootAssemblyCoordinateWrite
  NLABalancedRecoveryStageSequence
open scoped Classical

def round : Program := sequenceProgram writer updateProgram

def candidate {n : ℕ} (f : Fin n → EuclideanSpace ℂ (Fin n)) (j k : Fin n) :=
  Function.update f j (EuclideanSpace.single k (1:ℂ))

theorem word_bounded (n base : ℕ) (j : Fin n) (i u : ℕ) (hi : i<n) (hu : u<2) :
    base ≤ word n base j.val i+u ∧ word n base j.val i+u<base+2*(n*n) := by
  rw [word_eq]
  have hm : n*(i+1)≤n*n := Nat.mul_le_mul_left _ hi
  have hj:=j.isLt
  rw [Nat.mul_succ] at hm
  omega

theorem outside_write (n base : ℕ) (j k : Fin n) (b : ℕ→ℝ) (a : ℕ)
    (ha : a<base ∨ base+2*(n*n)≤a) : written n base j.val k.val b a=b a := by
  apply written_frame
  intro i hi u hu
  have := word_bounded n base j i u hi hu
  omega

theorem inherited_span {n : ℕ} (f : Fin n → EuclideanSpace ℂ (Fin n)) (j k : Fin n) :
    (candidate f j k) '' Set.Iio j=f '' Set.Iio j := by
  apply Set.EqOn.image_eq
  intro i hi
  exact Function.update_of_ne (ne_of_lt hi) _ _

structure Result (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j k : Fin n)
    (s o : MachineState) : Prop extends Parameters n source output reference residual frontier o where
  counter : o.indices 92010=j.val
  flag : o.indices 147610=(if EuclideanSpace.single k (1:ℂ)∈Submodule.span ℂ (f '' Set.Iio j) then 0 else 1)
  source_columns : ∀ i, matrixColumn n source o.memory i=candidate f j k i
  previous : ∀ i : Fin n,i.val<j.val → outputColumn n output o.memory i=scaledGram f c i
  accepted : EuclideanSpace.single k (1:ℂ)∉Submodule.span ℂ (f '' Set.Iio j) →
    0<computedScale o ∧ outputColumn n output o.memory j=
      scaledGram (candidate f j k) (updatedScale c j (computedScale o)) j ∧
    (127/128:ℝ)≤‖outputColumn n output o.memory j‖^2 ∧ ‖outputColumn n output o.memory j‖^2≤1
  memory : ∀ a, a<source ∨ frontier≤a → o.memory a=s.memory a
  indices : ∀ i : ℕ, 150000 ≤ i → o.indices i=s.indices i
  reals : ∀ i : ℕ, 200 ≤ i → o.registers i=s.registers i

/-- Write a standard coordinate into the current source slot, test it, and conditionally store
its normalized column. The data quantified here are the contents of the input state. -/
theorem one_round (n source output reference residual frontier : ℕ)
    (f : Fin n → EuclideanSpace ℂ (Fin n)) (c : Fin n → ℂ) (j k : Fin n)
    (hc : ∀ i,c i ≠ 0) (s : MachineState) (pc : s.pc=0)
    (params : Parameters n source output reference residual frontier s)
    (counter : s.indices 92010=j.val) (coordinate : s.indices 150000=k.val)
    (sourceWord : ∀ i : Fin n, matrixColumn n source s.memory i=f i)
    (prev : ∀ i : Fin n, i.val<j.val → outputColumn n output s.memory i=scaledGram f c i) :
    ∃ t o,execute round t s=some o ∧ Halted round o ∧ t≤(44*n+28)*j.val+147*n+277 ∧
      Result n source output reference residual frontier f c j k s o := by
  obtain ⟨m,em,hm,mem⟩:=write_words n source j.val k.val s pc params.count params.input counter params.stride params.one params.two coordinate
  have pm : Parameters n source output reference residual frontier m := by
    apply params.transfer
    intro i hi
    apply execute_keeps_index writer i _ _ _ _ em
    simp [fixedIndices] at hi
    rcases hi with h|h|h|h|h|h|h|h|h|h <;> subst i <;> unfold programKeepsIndex <;> decide
  have jm:=(execute_keeps_index writer 92010 _ _ _ (by unfold programKeepsIndex;decide) em).trans counter
  have high (i : ℕ) (hi : 150000 ≤ i) := execute_keeps_index writer i _ _ _ (programIndexWritesBelow_keeps writer 150000 i (by unfold programIndexWritesBelow;decide) hi) em
  have realHigh (i : ℕ) (hi : 200 ≤ i) := NLARealRegisterFrames.execute_keeps_large_reals writer 200 _ _ _ (by unfold NLARealRegisterFrames.programRealWritesBelow;decide) em i hi
  have family : matrixColumn n source s.memory=f := funext sourceWord
  have gf (i : Fin n) : matrixColumn n source m.memory i=candidate f j k i := by
    rw [mem,written_columns,family];rfl
  have preserved (a : ℕ) (ha : a<source ∨ source+2*(n*n)≤a) : m.memory a=s.memory a := by
    rw [mem];exact outside_write n source j k s.memory a ha
  have old (i : Fin n) (hi : i.val<j.val) : outputColumn n output m.memory i=scaledGram (candidate f j k) c i := by
    rw [show scaledGram (candidate f j k) c i=scaledGram f c i from NLARootAssemblyCoordinatePrefix.scaled_before_write f c j i _ hi]
    rw [←prev i hi]
    apply vector_words_eq
    intro u hu
    have hspan:=params.source_span
    have h0 : source+2*(n*n)≤output+2*n*i.val+2*u := by omega
    simp only [NLAPolynomialDegree.readComplex,preserved _ (Or.inr h0),preserved _ (Or.inr (by omega : source+2*(n*n)≤output+2*n*i.val+2*u+1))]
  obtain ⟨u,o,eo,ho,cu,rs⟩:=update_current _ _ _ _ _ _ (candidate f j k) c j hc {m with pc:=0}
    rfl (pm.pc_transfer _) jm gf old
  have ex:=execute_sequence writer updateProgram s m o _ u em hm eo
  have gval : candidate f j k j=EuclideanSpace.single k (1:ℂ) := Function.update_self _ _ _
  have gs := inherited_span f j k
  have hspan:=params.source_span
  have br:=params.reference_eq
  have sr:=params.residual_eq
  have fr:=params.frontier_eq
  refine ⟨_,_,ex,halted_sequence _ _ _ ho,by omega,?_⟩
  refine ⟨rs.toParameters.pc_transfer _,rs.counter,?_,?_,?_,?_,?_,?_,?_⟩
  · have ff:=rs.flag
    by_cases hin : EuclideanSpace.single k (1:ℂ) ∈ Submodule.span ℂ (f '' Set.Iio j) <;>
      simpa [gs,gval,hin,relocateState] using ff
  · intro i
    rw [←gf i]
    apply PiLp.ext
    intro l
    have hb:=word_bounded n source i l.val 0 l.isLt (by decide)
    have hb':=word_bounded n source i l.val 1 l.isLt (by decide)
    have p : source+2*(l.val*n+i.val)=word n source i.val l.val := by rw [word_eq];ring
    change Complex.mk (o.memory _) (o.memory _) = Complex.mk (m.memory _) (m.memory _)
    simp only [p,rs.memory _ (Or.inl (by omega : word n source i.val l.val<output+2*n*j.val)),
      rs.memory _ (Or.inl (by omega : word n source i.val l.val+1<output+2*n*j.val))]
  · intro i hi
    exact (rs.previous i hi).trans (NLARootAssemblyCoordinatePrefix.scaled_before_write f c j i _ hi)
  · intro hi
    apply rs.accepted
    simpa only [gs,gval] using hi
  · intro a ha
    exact (rs.memory a (by omega)).trans (preserved a (by omega))
  · exact fun i hi=>(rs.indices i hi).trans (high i hi)
  · exact fun i hi=>(rs.reals i hi).trans (realHigh i hi)

end NLARootAssemblyCoordinateRound
end
