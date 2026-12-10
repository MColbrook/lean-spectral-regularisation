module


public import SpectralRegularisation.Implementation.RootAssemblyPrivateReturnArgsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPrivateReturn
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement

theorem decoded_words (d : ℕ) {m t : ℕ→ℝ} (same : ∀ i,i<words d → m i=t i) :
    decodeOutput d m=decodeOutput d t := by
  have cmp (b i : ℕ) (fit : b+2*i+1<words d) : readComplex m b i=readComplex t b i := by
    apply Complex.ext
    · exact same _ (by omega)
    · exact same _ fit
  unfold decodeOutput
  congr 1
  · funext i j
    have row : i.val*d+j.val<d*d:=by simpa only [Nat.mul_comm d i.val] using rowMajor_lt d i.val j.val i.isLt j.isLt
    apply cmp
    simp only [words,Nat.mul_assoc];omega
  · funext i
    have hi:=i.isLt
    apply cmp
    simp only [words,Nat.mul_assoc];omega
  · funext i j
    have row : i.val*d+j.val<d*d:=by simpa only [Nat.mul_comm d i.val] using rowMajor_lt d i.val j.val i.isLt j.isLt
    apply cmp
    simp only [words,Nat.mul_assoc];omega
  · funext i j
    have row : i.val*d+j.val<d*d:=by simpa only [Nat.mul_comm d i.val] using rowMajor_lt d i.val j.val i.isLt j.isLt
    apply cmp
    simp only [words,Nat.mul_assoc];omega

end NLARootAssemblyPrivateReturn
end
