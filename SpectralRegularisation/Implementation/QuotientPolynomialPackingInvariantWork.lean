module

public import SpectralRegularisation.Implementation.QuotientPolynomialPackingCachedWork
public import SpectralRegularisation.Implementation.PolynomialDegreeWork203502Dependency

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientPolynomialPackingInvariant
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAQuotientPolynomialPackingProgram NLAQuotientPolynomialPackingCalls
open NLAQuotientPolynomialPackingCached

def packedValue (m b source : ℕ) (memory : ℕ → ℝ) (q r i : ℕ) : ℂ :=
  if r<q ∧ i<b then readComplex memory source (r*b+i) else 0

structure RunInvariant (m b source output : ℕ) (initial : MachineState)
    (q : ℕ) (s : MachineState) : Prop where
  cached : Cached m b source output q s
  upper : q ≤ m
  values : ∀r,r<2*m → ∀i,i<2*b →
    readComplex s.memory output (r*(2*b)+i)=packedValue m b source initial.memory q r i
  memoryFrame : ∀x,x<output ∨ output+8*m*b ≤ x → s.memory x=initial.memory x
  indexFrame : ∀i,66200 ≤ i → s.indices i=initial.indices i
  realFrame : ∀i,10 ≤ i → s.registers i=initial.registers i

theorem readComplex_congr_at (a c : ℕ → ℝ) (base i : ℕ)
    (hr : a (base+2*i)=c (base+2*i)) (hi : a (base+2*i+1)=c (base+2*i+1)) :
    readComplex a base i=readComplex c base i := by
  apply Complex.ext <;> assumption

theorem readComplex_rebase (memory : ℕ → ℝ) (base row width i : ℕ) :
    readComplex memory (base+2*(row*width)) i=readComplex memory base (row*width+i) := by
  apply Complex.ext <;> simp only [readComplex] <;> congr 1 <;> ring

theorem table_word_bound (m b r i : ℕ) (hr : r<2*m) (hi : i<2*b) :
    2*(r*(2*b)+i)+1<8*m*b := by
  have hrow : r+1 ≤ 2*m := by omega
  have hx:=Nat.mul_le_mul_right (2*b) hrow
  nlinarith

theorem source_word_bound (m b r i : ℕ) (hr : r<m) (hi : i<b) :
    2*(r*b+i)+1<2*m*b := by
  have hrow : r+1 ≤ m := by omega
  have hx:=Nat.mul_le_mul_right b hrow
  nlinarith

theorem row_word_outside (b q r i : ℕ) (hi : i<2*b) (h : r ≠ q ∨ b ≤ i) :
    (2*(r*(2*b)+i)+1<q*(4*b)) ∨
      q*(4*b)+2*b ≤ 2*(r*(2*b)+i) := by
  by_cases hrq : r<q
  · left
    have hrow : r+1 ≤ q := by omega
    have hx:=Nat.mul_le_mul_right (2*b) hrow
    nlinarith
  · right
    by_cases heq : r=q
    · subst r
      have hib : b ≤ i := by tauto
      nlinarith
    · have hrow : q+1 ≤ r := by omega
      have hx:=Nat.mul_le_mul_right (2*b) hrow
      nlinarith

theorem source_preserved (m b source output : ℕ) (initial s : MachineState)
    (hsep : source+2*m*b ≤ output)
    (hf : ∀x,x<output ∨ output+8*m*b ≤ x → s.memory x=initial.memory x)
    (r i : ℕ) (hr : r<m) (hi : i<b) :
    readComplex s.memory source (r*b+i)=readComplex initial.memory source (r*b+i) := by
  have hw:=source_word_bound m b r i hr hi
  apply readComplex_congr_at
  · apply hf
    left
    omega
  · apply hf
    left
    omega

theorem invariant_transfer (m b source output q : ℕ) (initial s u : MachineState)
    (h : RunInvariant m b source output initial q s)
    (hc : Cached m b source output q u) (hm : u.memory=s.memory)
    (hn : ∀i,66200 ≤ i → u.indices i=s.indices i)
    (hr : ∀i,10 ≤ i → u.registers i=s.registers i) :
    RunInvariant m b source output initial q u := by
  refine ⟨hc,h.upper,?_,?_,?_,?_⟩
  · intro r hri i hii
    rw [hm]
    exact h.values r hri i hii
  · intro x hx
    exact (congrFun hm x).trans (h.memoryFrame x hx)
  · intro i hi
    exact (hn i hi).trans (h.indexFrame i hi)
  · intro i hi
    exact (hr i hi).trans (h.realFrame i hi)

theorem pc_invariant (m b source output q pc : ℕ) (initial s : MachineState)
    (h : RunInvariant m b source output initial q s) :
    RunInvariant m b source output initial q {s with pc:=pc} := by
  apply invariant_transfer m b source output q initial s _ h
  · exact cached_transfer _ _ _ _ _ s _ h.cached (fun _ _=>rfl)
  · rfl
  · exact fun _ _=>rfl
  · exact fun _ _=>rfl

end NLAQuotientPolynomialPackingInvariant
