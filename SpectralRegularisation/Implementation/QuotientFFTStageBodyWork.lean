module

public import SpectralRegularisation.Implementation.QuotientFFTStageInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTStageBody
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientFFTStageProgram NLAQuotientFFTStageCached NLAQuotientFFTStageGeometry
open NLAQuotientFFTStageInvariant NLARootQuotientFFTSignedRotation

theorem read_two_other_vectors (D base q r v : ℕ) (before after : ℕ → ℝ)
    (hr : q≠r) (hv : q≠v)
    (hframe : ∀x,(x < base+r*(2*D) ∨ base+r*(2*D)+2*D ≤ x) →
      (x < base+v*(2*D) ∨ base+v*(2*D)+2*D ≤ x) → after x=before x)
    (i : ℕ) (hi : i < D) :
    readComplex after base (q*D+i)=readComplex before base (q*D+i) := by
  have hword (e : ℕ) (he : e < 2) :
      after (base+2*(q*D+i)+e)=before (base+2*(q*D+i)+e) := by
    rw [show base+2*(q*D+i)+e=base+q*(2*D)+2*i+e by ring]
    exact hframe _ (vector_word_outside D base q r i e hr hi he)
      (vector_word_outside D base q v i e hv hi he)
  apply Complex.ext
  · exact hword 0 (by decide)
  · exact hword 1 (by decide)

theorem body_invariant (leaf : Program) (D M g step source output t j : ℕ)
    (initial s u : MachineState) (hcap : step*(g*M) ≤ D)
    (hsep : source+bufferWords D M g ≤ output ∨ output+bufferWords D M g ≤ source)
    (ht : t < g) (hj : j < M) (h : Invariant D M g step source output initial t j s)
    (hu : ButterflyResult D (step*(g*j))
      (source+(t*M+j)*(2*D)) (source+((t+g)*M+j)*(2*D))
      (output+(t*(2*M)+j)*(2*D)) (output+(t*(2*M)+j+M)*(2*D)) s u) :
    Invariant D M g step source output initial t (j+1)
      (countedLoopBump u 55207 55291 (address leaf 3)) := by
  have idx:=vector_indices M g t j ht hj
  have hs : step*(g*j) ≤ D :=
    (Nat.mul_le_mul_left step (Nat.mul_le_mul_left g (Nat.le_of_lt hj))).trans hcap
  have hreadA (i : ℕ) (hi : i < D) :
      readComplex s.memory (source+(t*M+j)*(2*D)) i=
        readComplex initial.memory source ((t*M+j)*D+i) := by
    rw [complex_vector_address]
    exact read_source_kept D (2*g*M) source output initial.memory s.memory hsep h.memoryFrame _ i idx.1 hi
  have hreadB (i : ℕ) (hi : i < D) :
      readComplex s.memory (source+((t+g)*M+j)*(2*D)) i=
        readComplex initial.memory source (((t+g)*M+j)*D+i) := by
    rw [complex_vector_address]
    exact read_source_kept D (2*g*M) source output initial.memory s.memory hsep h.memoryFrame _ i idx.2.1 hi
  have hrot (i : ℕ) (hi : i < D) :
      rotate D (step*(g*j)) (fun k=>readComplex s.memory (source+((t+g)*M+j)*(2*D)) k) i=
        rotate D (step*(g*j)) (fun k=>readComplex initial.memory source (((t+g)*M+j)*D+k)) i :=
    rotate_ext D (step*(g*j)) _ _ hs hreadB i hi
  refine ⟨bump_inner_cached leaf D M g step source output t j u
    (butterfly_cached D M g step source output t j _ _ _ _ _ s u h.cached hu),?_,?_,?_,?_,?_⟩
  · intro a ha b hb hd i hi
    change readComplex u.memory output ((a*(2*M)+b)*D+i)=_
    by_cases hold : Before t j a b
    · have hr : a*(2*M)+b≠t*(2*M)+j := by
        simpa using past_vector_distinct M t j a b 0 0 hb hj (by decide) (by decide) hold
      have hv : a*(2*M)+b≠t*(2*M)+j+M := by
        simpa using past_vector_distinct M t j a b 0 1 hb hj (by decide) (by decide) hold
      rw [read_two_other_vectors D output _ _ _ s.memory u.memory hr hv hu.memoryFrame i hi]
      exact h.plus a ha b hb hold i hi
    · have hab : a=t ∧ b=j:=by unfold Before at hd hold;omega
      rcases hab with ⟨rfl,rfl⟩
      rw [←complex_vector_address,hu.plus i hi,hreadA i hi,hrot i hi]
      rfl
  · intro a ha b hb hd i hi
    change readComplex u.memory output ((a*(2*M)+b+M)*D+i)=_
    by_cases hold : Before t j a b
    · have hr : a*(2*M)+b+M≠t*(2*M)+j := by
        simpa using past_vector_distinct M t j a b 1 0 hb hj (by decide) (by decide) hold
      have hv : a*(2*M)+b+M≠t*(2*M)+j+M := by
        simpa using past_vector_distinct M t j a b 1 1 hb hj (by decide) (by decide) hold
      rw [read_two_other_vectors D output _ _ _ s.memory u.memory hr hv hu.memoryFrame i hi]
      exact h.minus a ha b hb hold i hi
    · have hab : a=t ∧ b=j:=by unfold Before at hd hold;omega
      rcases hab with ⟨rfl,rfl⟩
      rw [←complex_vector_address,hu.minus i hi,hreadA i hi,hrot i hi]
      rfl
  · intro x hx
    change u.memory x=initial.memory x
    have hlo:=vector_span D (2*g*M) output (t*(2*M)+j) idx.2.2.1
    have hhi:=vector_span D (2*g*M) output (t*(2*M)+j+M) idx.2.2.2
    have hox : x < output ∨ output+(2*g*M)*(2*D) ≤ x:=hx
    rw [hu.memoryFrame x (by rcases hox with hox|hox;left;omega;right;omega)
      (by rcases hox with hox|hox;left;omega;right;omega)]
    exact h.memoryFrame x hx
  · intro i hi
    change Function.update u.indices 55207 (u.indices 55207+u.indices 55291) i=initial.indices i
    rw [Function.update_of_ne (by omega : i≠55207),hu.indices i (Or.inr (by omega))]
    exact h.indexFrame i hi
  · intro i hi
    exact (hu.reals i hi).trans (h.realFrame i hi)

end NLAQuotientFFTStageBody
