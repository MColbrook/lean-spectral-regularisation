module

public import SpectralRegularisation.Implementation.RootBatchGatherSignsWork

@[expose] public section

/-! Value and residue of the descending radix step, plus unbiasing
the extracted digit into one signed row product. Reuses the proved
no-carry identity and the paper's dyadic selector. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation

theorem top_digit (bits j : ℕ) (d : ℕ→ℕ) (hd : ∀ i<j+1,d i<2^bits) :
    let b:=((2^bits:ℕ):ℝ)
    let x:=(radixEncode (2^bits) (j+1) d:ℝ)
    let y:=dyadicSelect bits x (b^(j+1))
    y=(d j:ℝ)*b^j ∧ x-y=(radixEncode (2^bits) j d:ℝ) ∧ y/(b^j)=(d j:ℝ) := by
  dsimp only
  let b:=((2^bits:ℕ):ℝ)
  have bp : (0:ℝ)<b:=by dsimp [b];positivity
  have powpos : 0<b^j:=pow_pos bp j
  have rem : (radixEncode (2^bits) j d:ℝ)<b^j:=by
    dsimp [b]
    exact_mod_cast radixEncode_lt (2^bits) j d (by positivity) (fun i hi=>hd i (by omega))
  have split : (radixEncode (2^bits) (j+1) d:ℝ)=(radixEncode (2^bits) j d:ℝ)+(d j:ℝ)*b^j:=by
    dsimp [b];rw [radixEncode_succ_high];push_cast;rfl
  have w : b^(j+1)=(2:ℝ)^bits*b^j:=by rw [pow_succ'];simp [b]
  have select : dyadicSelect bits (radixEncode (2^bits) (j+1) d:ℝ) (b^(j+1))=(d j:ℝ)*b^j:=by
    rw [w]
    apply dyadicSelect_correct bits (d j) _ _ powpos (hd j (by omega))
    · rw [split];exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    · rw [split];nlinarith
  change _ ∧ _ ∧ _
  refine ⟨select,?_,?_⟩
  · rw [show dyadicSelect bits _ _=_ from select,split];ring
  · exact select ▸ mul_div_cancel_right₀ _ (ne_of_gt powpos)

theorem signed_row_value (bits a n : ℕ) (H : ℤ) (M : ℕ→ℕ→ℤ) (σ : ℕ→ℤ) (i : ℕ) (hi : i<a)
    (bounds : ∀ r<a,∀ j<n,-H≤M r j) (signs : ∀ j<n,-H≤σ j) :
    (biasedDigit n H M σ i:ℝ)-(preparePackedMatrix bits a n H M).rowBias i-
      (H:ℝ)*(∑ j∈Finset.range n,(σ j:ℝ))=∑ j∈Finset.range n,(M i j:ℝ)*(σ j:ℝ) := by
  have e:=packedProduct_unbias a n H M σ bounds signs i hi
  have eq:=congrArg (fun w : ℤ=>(w:ℝ)) e
  push_cast at eq
  simp only [preparePackedMatrix]
  linarith

end NLARootBatch.Packed
end
