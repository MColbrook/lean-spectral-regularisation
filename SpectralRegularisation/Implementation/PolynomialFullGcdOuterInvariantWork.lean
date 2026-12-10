module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterInitialWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterPrefixWork

@[expose] public section

/-! Ghost canonical-prefix and ordinary-memory invariant for the outer loop.
The root input theorem must construct this invariant from the raw inputs;
it is never an oracle or an extra machine input. -/
noncomputable section
namespace NLAPolynomialFullGcdOuterInvariant
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdAlgebra NLAPolynomialFullGcdStep NLAPolynomialResultantPrefix
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAResultantScalarFactorMachine (word)

structure LoopInvariant (originalF originalG : Polynomial ℂ) (size cut : ℕ)
    (f g : Polynomial ℂ) (s : MachineState) : Prop where
  original_nonzero : originalF ≠ 0
  original_order : originalG.natDegree ≤ originalF.natDegree
  original_size : originalF.natDegree+1 ≤ size
  nonzero : f ≠ 0
  degree_order : g.natDegree ≤ f.natDegree
  degree_cut : f.natDegree ≤ cut
  pair : act (partialTransform cut originalF originalG) originalF originalG=(f,g)
  zero : s.indices 15040=0
  capacity : s.indices 15000=2*size
  saved_size : s.indices 15001=size
  count_f : s.indices 15010 ≤ size
  count_g : s.indices 15011 ≤ size
  degree_f : f.degree < (s.indices 15010 : WithBot ℕ)
  degree_g : g.degree < (s.indices 15011 : WithBot ℕ)
  f_before : s.indices 15012+2*s.indices 15010 ≤ s.indices 15014
  g_before : s.indices 15013+2*s.indices 15011 ≤ s.indices 15014
  f_words : ∀ i < s.indices 15010,readComplex s.memory (s.indices 15012) i=f.coeff i
  g_words : ∀ i < s.indices 15011,readComplex s.memory (s.indices 15013) i=g.coeff i
  matrix_count : s.indices 15005 ≤ 2*size
  matrix_before : s.indices 15004+8*s.indices 15005 ≤ s.indices 15014
  matrix_words : TransformWords s.memory (s.indices 15004) (s.indices 15005)
    (partialTransform cut originalF originalG)
  matrix_support : ∀ r < 4,(NLAPolynomialMatrixJoin.entry (partialTransform cut originalF originalG) r).degree <
    (s.indices 15005 : WithBot ℕ)
  weight : word s 64 65=prefixWeight cut originalF originalG

theorem size_positive {originalF originalG f g : Polynomial ℂ} {size cut : ℕ} {s : MachineState}
    (h : LoopInvariant originalF originalG size cut f g s) : 0 < size := by
  have b:=h.original_size
  omega

theorem current_effective_count {originalF originalG f g : Polynomial ℂ} {size cut : ℕ} {s : MachineState}
    (h : LoopInvariant originalF originalG size cut f g s) : f.natDegree+1 ≤ s.indices 15010 := by
  have b:=h.degree_f
  rw [degree_eq_natDegree h.nonzero] at b
  exact_mod_cast b

theorem initialize_invariant (N M sourceF sourceG arena : ℕ) (f g : Polynomial ℂ)
    (hf : f.degree < (N : WithBot ℕ)) (hg : g.degree < (M : WithBot ℕ))
    (hNonzero : f ≠ 0) (hOrder : g.natDegree ≤ f.natDegree)
    (initial : MachineState) (hpc : initial.pc=0)
    (hN : initial.indices 2000=N) (hM : initial.indices 2001=M)
    (hF : initial.indices 2002=sourceF) (hG : initial.indices 2003=sourceG)
    (hA : initial.indices 2004=arena)
    (hFBefore : sourceF+2*N ≤ arena) (hGBefore : sourceG+2*M ≤ arena)
    (hFWords : ∀ i < N,readComplex initial.memory sourceF i=f.coeff i)
    (hGWords : ∀ i < M,readComplex initial.memory sourceG i=g.coeff i) :
    ∃ final,execute NLAPolynomialFullGcdOuterInitial.initializeProgram 45 initial=some final ∧
      Halted NLAPolynomialFullGcdOuterInitial.initializeProgram final ∧
      LoopInvariant f g (N+M) (f.natDegree+1) f g final ∧
      (∀ x, x < arena ∨ arena+8 ≤ x → final.memory x=initial.memory x) ∧
      (∀ i, 15060 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i, 66 ≤ i → final.registers i=initial.registers i) := by
  obtain ⟨out,eo,ho,indices,tWords,weight,mem,ix,reg⟩:=
    NLAPolynomialFullGcdOuterInitial.initializeProgram_correct initial hpc
  have frame (i : ℕ) (hi : 8 ≤ i) : out.indices i=
      (NLANaturalIndexCode.run NLAPolynomialFullGcdOuterProgram.initialAssignments initial).indices i :=
    indices i (by omega) (by omega) (by omega)
  have vals:=NLAPolynomialFullGcdOuterArguments.initial_values initial
  have zero : out.indices 15040=0 := (frame _ (by decide)).trans vals.1
  have cap : out.indices 15000=2*(N+M) := by
    rw [frame _ (by decide),vals.2.2.2.2.2.1,hN,hM]
  have total : out.indices 15001=N+M := by
    rw [frame _ (by decide),vals.2.2.2.2.1,hN,hM]
  have rb : out.indices 15004=arena := by
    rw [frame _ (by decide),vals.2.2.2.2.2.2.1,hA]
  have rc : out.indices 15005=1 := (frame _ (by decide)).trans vals.2.2.2.2.2.2.2.1
  have n : out.indices 15010=N := by
    rw [frame _ (by decide),vals.2.2.2.2.2.2.2.2.1,hN]
  have m : out.indices 15011=M := by
    rw [frame _ (by decide),vals.2.2.2.2.2.2.2.2.2.1,hM]
  have fb : out.indices 15012=sourceF := by
    rw [frame _ (by decide),vals.2.2.2.2.2.2.2.2.2.2.1,hF]
  have gb : out.indices 15013=sourceG := by
    rw [frame _ (by decide),vals.2.2.2.2.2.2.2.2.2.2.2.1,hG]
  have front : out.indices 15014=arena+8 := by
    rw [frame _ (by decide),vals.2.2.2.2.2.2.2.2.2.2.2.2.1,hA]
  have pN : f.natDegree+1 ≤ N := by
    rw [degree_eq_natDegree hNonzero] at hf
    exact_mod_cast hf
  have fullMem : ∀ x, x < arena ∨ arena+8 ≤ x → out.memory x=initial.memory x := by
    simpa only [hA] using mem
  have initialPrefix:=NLAPolynomialFullGcdOuterPrefix.initial_prefix f g hOrder
  refine ⟨out,eo,ho,?_,fullMem,ix,reg⟩
  refine ⟨hNonzero,hOrder,by omega,hNonzero,hOrder,by omega,?_,zero,cap,total,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [initialPrefix.1,act_identity]
  · rw [n];omega
  · rw [m];omega
  · simpa only [n] using hf
  · simpa only [m] using hg
  · rw [fb,n,front];omega
  · rw [gb,m,front];omega
  · intro i hi
    rw [fb]
    have hi' : i < N := by simpa only [n] using hi
    exact (NLAPolynomialFullGcdNonbaseMemory.readComplex_transfer_below initial.memory out.memory sourceF N arena
      hFBefore (fun x hx=>fullMem x (Or.inl hx)) i hi').trans (hFWords i hi')
  · intro i hi
    rw [gb]
    have hi' : i < M := by simpa only [m] using hi
    exact (NLAPolynomialFullGcdNonbaseMemory.readComplex_transfer_below initial.memory out.memory sourceG M arena
      hGBefore (fun x hx=>fullMem x (Or.inl hx)) i hi').trans (hGWords i hi')
  · rw [rc];omega
  · rw [rb,rc,front]
  · rw [rb,rc,initialPrefix.1]
    simpa only [hA] using tWords
  · intro r hr
    rw [initialPrefix.1,rc]
    interval_cases r <;> simp [NLAPolynomialMatrixJoin.entry,identity]
  · rw [initialPrefix.2]
    exact weight

end NLAPolynomialFullGcdOuterInvariant
end
