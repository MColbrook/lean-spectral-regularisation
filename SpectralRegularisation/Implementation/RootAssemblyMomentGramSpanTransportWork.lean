module

public import SpectralRegularisation.Implementation.RootAssemblyMomentCachePhysicalWindowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.Packed
theorem IntegerGramBank.on_span {n d p ptr:ℕ}{R:ℕ→ℕ→ℂ}{a f:MachineState}
    (src:IntegerGramBank n d p R ptr a)(room:ptr+2*((n-d)*(n-d))≤f.indices 31)
    (words:∀z,ptr≤z → z<ptr+2*((n-d)*(n-d)) → f.memory z=a.memory z):IntegerGramBank n d p R ptr f:=by
  refine ⟨room,?_⟩
  intro i j;obtain ⟨r,z,read,rest⟩:=src.entries i j
  have up:=Nat.mul_le_mul_right (n-d) j.isLt;rw [Nat.succ_mul] at up
  have hi:=i.isLt
  let offset:=j.val*(n-d)+i.val
  have bound:2*offset+1<2*((n-d)*(n-d)):=by dsimp [offset];omega
  have re:=words (ptr+2*offset) (Nat.le_add_right _ _) (by omega)
  have im:=words (ptr+2*offset+1) (by omega) (by omega)
  refine ⟨r,z,?_,rest⟩
  change NLAPolynomialDegree.readComplex f.memory ptr offset=_
  rw [show NLAPolynomialDegree.readComplex f.memory ptr offset=NLAPolynomialDegree.readComplex a.memory ptr offset by
    unfold NLAPolynomialDegree.readComplex;rw [re,im]]
  exact read
end NLARootBatch.MomentConstruction
end
