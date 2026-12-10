module

public import SpectralRegularisation.Implementation.QuotientPolynomialFoldInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientPolynomialFoldEffects
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientPolynomialFoldInvariant

theorem readComplex_shift (memory : ℕ→ℝ) (base k i : ℕ) :
    readComplex memory (base+2*k) i=readComplex memory base (k+i) := by
  simpa only [Nat.mul_one] using NLAQuotientPolynomialPackingInvariant.readComplex_rebase memory base k 1 i

theorem subtracted_row_values (L D source output q : ℕ) (initial s u : MachineState)
    (h : RunInvariant L D source output initial q s) (hq : q<L)
    (hsep : source+4*L*D ≤ output ∨ output+2*L*D ≤ source)
    (hv : ∀i,i<D → readComplex u.memory (output+q*(2*D)) i=
      readComplex s.memory (source+q*(4*D)) i-readComplex s.memory (source+q*(4*D)+2*D) i)
    (hf : ∀x,x<output+q*(2*D) ∨ output+q*(2*D)+2*D ≤ x → u.memory x=s.memory x) :
    ∀r,r<q+1 → ∀i,i<D → readComplex u.memory output (r*D+i)=foldedValue D source initial.memory r i := by
  intro r hr i hi
  by_cases heq : r=q
  · subst r
    have hc:=hv i hi
    have ho : output+q*(2*D)=output+2*(q*D) := by ring
    have hl : source+q*(4*D)=source+2*(q*(2*D)) := by ring
    have hh : source+q*(4*D)+2*D=source+2*(q*(2*D)+D) := by ring
    rw [hh,hl,ho,readComplex_shift,readComplex_shift,readComplex_shift] at hc
    have hidx:=row_indices_lt L D q i hq hi
    rw [hc,NLAQuotientPolynomialFoldInvariant.source_preserved L D source output initial s hsep h.memoryFrame _ hidx.1,
      NLAQuotientPolynomialFoldInvariant.source_preserved L D source output initial s hsep h.memoryFrame _ hidx.2]
    rfl
  · have hrq : r<q := by omega
    have hb:=row_word_before D q r i hrq hi
    have hm : readComplex u.memory output (r*D+i)=readComplex s.memory output (r*D+i) := by
      apply NLAQuotientPolynomialPackingInvariant.readComplex_congr_at
      · apply hf
        left;omega
      · apply hf
        left;omega
    exact hm.trans (h.values r hrq i hi)

theorem subtracted_row_frame (L D output q : ℕ) (initial s u : MachineState) (hq : q<L)
    (h : ∀x,x<output ∨ output+2*L*D ≤ x → s.memory x=initial.memory x)
    (hf : ∀x,x<output+q*(2*D) ∨ output+q*(2*D)+2*D ≤ x → u.memory x=s.memory x) :
    ∀x,x<output ∨ output+2*L*D ≤ x → u.memory x=initial.memory x := by
  intro x hx
  have hrow : q+1 ≤ L := by omega
  have hb:=Nat.mul_le_mul_right (2*D) hrow
  apply (hf x ?_).trans (h x hx)
  rcases hx with hl|hr
  · left;omega
  · right;nlinarith

end NLAQuotientPolynomialFoldEffects
