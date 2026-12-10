module

public import SpectralRegularisation.Implementation.RootBatchWidenMomentRowAddressWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentEmbed
abbrev memWord:=NLAPolynomialDegree.readComplex
theorem read_before {u v:ℕ→ℝ} {B ptr j:ℕ} (f:∀x,x<B → u x=v x) (inside:ptr+2*j+1<B):
    memWord u ptr j=memWord v ptr j:=by
  apply Complex.ext <;> apply f <;> omega
theorem read_shift (u:ℕ→ℝ) (B shift j:ℕ):memWord u (B+2*shift) j=memWord u B (shift+j):=by
  unfold memWord NLAPolynomialDegree.readComplex
  rw [show B+2*shift+2*j=B+2*(shift+j) by omega]
structure WordBlock (old new:ℕ→ℝ) (B len:ℕ) (value:ℕ→ℂ):Prop where
  away:∀x,x<B ∨ B+2*len≤x → new x=old x
  cells:∀ i,i<len → memWord new B i=value i
theorem block_zero (old:ℕ→ℝ)(B:ℕ)(value:ℕ→ℂ):WordBlock old old B 0 value:=
  ⟨fun _ _=>rfl,fun _ h=>by omega⟩
theorem WordBlock.append {a b c:ℕ→ℝ}{B n m:ℕ}{v:ℕ→ℂ}(h:WordBlock a b B n v)
    (k:WordBlock b c (B+2*n) m (fun j=>v (n+j))):WordBlock a c B (n+m) v:=by
  constructor
  · intro x hx;exact (k.away _ (by omega)).trans (h.away _ (by omega))
  · intro i bound;by_cases low:i<n
    · exact (read_before (fun x hx=>k.away x (Or.inl hx)) (by omega)).trans (h.cells i low)
    · let j:=i-n
      have eq:n+j=i:=by dsimp [j];omega
      have hit:=k.cells j (by dsimp [j];omega)
      rw [read_shift,eq] at hit
      exact hit
theorem WordBlock.changeValues {a b:ℕ→ℝ}{B n:ℕ}{u v:ℕ→ℂ}(h:WordBlock a b B n u)(eq:∀j,j<n → u j=v j):WordBlock a b B n v:=
  ⟨h.away,fun j hj=>(h.cells j hj).trans (eq j hj)⟩
end NLARootBatch.MomentEmbed
end
