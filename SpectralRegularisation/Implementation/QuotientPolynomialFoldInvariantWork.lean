module

public import SpectralRegularisation.Implementation.QuotientPolynomialFoldCachedWork
public import SpectralRegularisation.Implementation.QuotientPolynomialPackingInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientPolynomialFoldInvariant
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientPolynomialFoldProgram NLAQuotientPolynomialFoldCached
open NLAQuotientPolynomialPackingInvariant

def foldedValue (D source : ℕ) (memory : ℕ→ℝ) (r i : ℕ) : ℂ :=
  readComplex memory source (r*(2*D)+i)-readComplex memory source (r*(2*D)+D+i)

structure RunInvariant (L D source output : ℕ) (initial : MachineState)
    (q : ℕ) (s : MachineState) : Prop where
  cached : Cached L D source output q s
  upper : q ≤ L
  values : ∀r,r<q → ∀i,i<D → readComplex s.memory output (r*D+i)=foldedValue D source initial.memory r i
  memoryFrame : ∀x,x<output ∨ output+2*L*D ≤ x → s.memory x=initial.memory x
  indexFrame : ∀i,67200 ≤ i → s.indices i=initial.indices i
  realFrame : ∀i,10 ≤ i → s.registers i=initial.registers i

theorem row_indices_lt (L D q i : ℕ) (hq : q<L) (hi : i<D) :
    q*(2*D)+i<2*L*D ∧ q*(2*D)+D+i<2*L*D := by
  have hrow : q+1 ≤ L := by omega
  have hx:=Nat.mul_le_mul_right (2*D) hrow
  constructor <;> nlinarith

theorem row_word_before (D q r i : ℕ) (hr : r<q) (hi : i<D) :
    2*(r*D+i)+1<q*(2*D) := by
  have hrow : r+1 ≤ q := by omega
  have hx:=Nat.mul_le_mul_right D hrow
  nlinarith

theorem row_separated (L D source output q : ℕ) (hq : q<L)
    (hsep : source+4*L*D ≤ output ∨ output+2*L*D ≤ source) :
    ((output+q*(2*D))+2*D ≤ source+q*(4*D) ∨
      source+q*(4*D)+2*D ≤ output+q*(2*D)) ∧
    ((output+q*(2*D))+2*D ≤ source+q*(4*D)+2*D ∨
      source+q*(4*D)+2*D+2*D ≤ output+q*(2*D)) := by
  have hrow : q+1 ≤ L := by omega
  have hout:=Nat.mul_le_mul_right (2*D) hrow
  have hsrc:=Nat.mul_le_mul_right (4*D) hrow
  constructor <;> rcases hsep with hl|hr
  · right;nlinarith
  · left;nlinarith
  · right;nlinarith
  · left;nlinarith

theorem source_preserved (L D source output : ℕ) (initial s : MachineState)
    (hsep : source+4*L*D ≤ output ∨ output+2*L*D ≤ source)
    (hf : ∀x,x<output ∨ output+2*L*D ≤ x → s.memory x=initial.memory x)
    (i : ℕ) (hi : i<2*L*D) : readComplex s.memory source i=readComplex initial.memory source i := by
  have hw : 2*i+1<4*L*D := by nlinarith
  apply readComplex_congr_at
  · apply hf
    rcases hsep with hl|hr
    · left;omega
    · right;omega
  · apply hf
    rcases hsep with hl|hr
    · left;omega
    · right;omega

theorem complex_subtraction (D left right output : ℕ) (s u : MachineState)
    (h : ∀j,j<2*D → u.memory (output+j)=s.memory (left+j)-s.memory (right+j)) :
    ∀i,i<D → readComplex u.memory output i=readComplex s.memory left i-readComplex s.memory right i := by
  intro i hi
  apply Complex.ext
  · exact h (2*i) (by omega)
  · simpa only [readComplex,Complex.sub_im,Nat.add_assoc] using h (2*i+1) (by omega)

theorem invariant_transfer (L D source output q : ℕ) (initial s u : MachineState)
    (h : RunInvariant L D source output initial q s)
    (hc : Cached L D source output q u) (hm : u.memory=s.memory)
    (hn : ∀i,67200 ≤ i → u.indices i=s.indices i)
    (hr : ∀i,10 ≤ i → u.registers i=s.registers i) :
    RunInvariant L D source output initial q u := by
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

theorem pc_invariant (L D source output q pc : ℕ) (initial s : MachineState)
    (h : RunInvariant L D source output initial q s) :
    RunInvariant L D source output initial q {s with pc:=pc} := by
  apply invariant_transfer L D source output q initial s _ h
  · exact cached_transfer _ _ _ _ _ s _ h.cached (fun _ _=>rfl)
  · rfl
  · exact fun _ _=>rfl
  · exact fun _ _=>rfl

end NLAQuotientPolynomialFoldInvariant
