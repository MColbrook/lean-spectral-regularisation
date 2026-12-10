module

public import SpectralRegularisation.Implementation.QuotientPolynomialPackingInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientPolynomialPackingEffects
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientPolynomialPackingInvariant

theorem copied_row_values (m b source output q : ℕ) (initial s u : MachineState)
    (h : RunInvariant m b source output initial q s) (hq : q<m)
    (hsep : source+2*m*b ≤ output)
    (hv : ∀i,i<b → readComplex u.memory (output+q*(4*b)) i=
      readComplex s.memory (source+q*(2*b)) i)
    (hf : ∀x,x<output+q*(4*b) ∨ output+q*(4*b)+2*b ≤ x → u.memory x=s.memory x) :
    ∀r,r<2*m → ∀i,i<2*b →
      readComplex u.memory output (r*(2*b)+i)=packedValue m b source initial.memory (q+1) r i := by
  intro r hr i hi
  by_cases hcurrent : r=q ∧ i<b
  · rcases hcurrent with ⟨heq,hib⟩
    subst r
    have hcopy:=hv i hib
    have ho : output+q*(4*b)=output+2*(q*(2*b)) := by ring
    have hs : source+q*(2*b)=source+2*(q*b) := by ring
    rw [ho,hs,readComplex_rebase,readComplex_rebase] at hcopy
    rw [hcopy,source_preserved m b source output initial s hsep h.memoryFrame q i hq hib]
    simp [packedValue,hib]
  · have hout:=row_word_outside b q r i hi (by omega)
    have hsame : readComplex u.memory output (r*(2*b)+i)=
        readComplex s.memory output (r*(2*b)+i) := by
      apply readComplex_congr_at
      · apply hf
        rcases hout with hl|hr
        · left;omega
        · right;omega
      · apply hf
        rcases hout with hl|hr
        · left;omega
        · right;omega
    rw [hsame,h.values r hr i hi]
    unfold packedValue
    split_ifs <;> first | rfl | omega

theorem copied_row_frame (m b output q : ℕ) (initial s u : MachineState) (hq : q<m)
    (h : ∀x,x<output ∨ output+8*m*b ≤ x → s.memory x=initial.memory x)
    (hf : ∀x,x<output+q*(4*b) ∨ output+q*(4*b)+2*b ≤ x → u.memory x=s.memory x) :
    ∀x,x<output ∨ output+8*m*b ≤ x → u.memory x=initial.memory x := by
  intro x hx
  have hrow : q+1 ≤ m := by omega
  have hb:=Nat.mul_le_mul_right (4*b) hrow
  apply (hf x ?_).trans (h x hx)
  rcases hx with hl|hr
  · left;omega
  · right;nlinarith

theorem row_separated (m b source output q : ℕ) (hq : q<m)
    (hsep : source+2*m*b ≤ output) :
    source+q*(2*b)+2*1*b ≤ output+q*(4*b) := by
  have hrow : q+1 ≤ m := by omega
  have hb:=Nat.mul_le_mul_right (2*b) hrow
  nlinarith

end NLAQuotientPolynomialPackingEffects
