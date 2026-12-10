module

public import SpectralRegularisation.Implementation.QuotientPolynomialPackingInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductWrapperGeometry
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientPolynomialPackingInvariant

def workspaceEnd (P out : ℕ) : ℕ := out+4*P+2048*P
def Separated (P source out : ℕ) : Prop := source+2*P ≤ out ∨ workspaceEnd P out ≤ source

theorem all_spans_inside (P N out : ℕ) (hN : N<2*P) :
    out+4*P+516*N ≤ workspaceEnd P out := by
 unfold workspaceEnd
 omega

theorem left_pad_separate (P N source out : ℕ) (hN : N<2*P) (hs : Separated P source out) :
    out+4*P+2*N ≤ source ∨ source+2*P ≤ out+4*P := by
 unfold Separated workspaceEnd at hs
 omega

theorem right_pad_separate (P N source out : ℕ) (hN : N<2*P) (hs : Separated P source out) :
    out+4*P+2*N+2*N ≤ source ∨ source+2*P ≤ out+4*P+2*N := by
 unfold Separated workspaceEnd at hs
 omega

theorem frame_of_span (outerStart outerEnd first last : ℕ) (s f : MachineState)
    (hfirst : outerStart ≤ first) (hlast : last ≤ outerEnd)
    (hf : ∀x,x<first ∨ last ≤ x → f.memory x=s.memory x) :
    ∀x,x<outerStart ∨ outerEnd ≤ x → f.memory x=s.memory x := by
 intro x hx
 apply hf
 omega

theorem frame_input_words (P source out : ℕ) (s f : MachineState)
    (hs : Separated P source out)
    (hf : ∀x,x<out ∨ workspaceEnd P out ≤ x → f.memory x=s.memory x) :
    ∀i,i<P → readComplex f.memory source i=readComplex s.memory source i := by
 intro i hi
 unfold Separated at hs
 apply readComplex_congr_at <;> apply hf <;> omega

theorem dfs_inputs_separate (P N out : ℕ) :
    out+4*P+2*N ≤ out+4*P+4*N ∧
      out+4*P+2*N+2*N ≤ out+4*P+4*N := by omega

theorem output_copy_separate (P N out : ℕ) : out+2*(2*P) ≤ out+4*P+4*N := by omega

end NLAQuotientProductWrapperGeometry
