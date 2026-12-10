module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheRetainWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation
theorem measured_restricted_gram_words {n d p ptr:ℕ} {R:ℕ→ℕ→ℂ} {a:MachineState}
    (measured:MeasuredTailGram n d p R ptr a)
    (gram:∀ i j:Fin (n-d),‖((tailMatrix d n R)ᴴ*(tailMatrix d n R)) i j‖≤16):
    let q:=n-d
    ptr+2*(q*q)≤a.indices 31 ∧ (∀ w<2*(q*q),|a.memory (ptr+w)|≤17) ∧
      ∀ i j:Fin q,‖NLAPolynomialDegree.readComplex a.memory ptr (j.val*q+i.val)-
        ((tailMatrix d n R)ᴴ*(tailMatrix d n R)) i j‖≤((2:ℝ)^p)⁻¹:=by
  intro q
  have accuracy(i j:Fin q):‖NLAPolynomialDegree.readComplex a.memory ptr (j.val*q+i.val)-
        ((tailMatrix d n R)ᴴ*(tailMatrix d n R)) i j‖≤((2:ℝ)^p)⁻¹:=by
    rw [←padded_inside i.isLt j.isLt];exact measured.entries i j
  have power:(1:ℝ)≤2^p:=one_le_pow₀ (by norm_num)
  have unit:((2:ℝ)^p)⁻¹≤1:=inv_le_one_of_one_le₀ power
  have absolute(i j:Fin q):‖NLAPolynomialDegree.readComplex a.memory ptr (j.val*q+i.val)‖≤17:=
    calc
      _ ≤ ‖NLAPolynomialDegree.readComplex a.memory ptr (j.val*q+i.val)-((tailMatrix d n R)ᴴ*tailMatrix d n R) i j‖+
        ‖((tailMatrix d n R)ᴴ*tailMatrix d n R) i j‖:=norm_le_norm_sub_add _ _
      _ ≤ 17:=by linarith only [accuracy i j,gram i j,unit]
  have leq:q≤tailOrder q:=by simp only [tailOrder];omega
  have mul:=Nat.mul_le_mul leq leq
  refine ⟨?_,?_,accuracy⟩
  · have cap:=measured.span;change ptr+2*(tailOrder q*tailOrder q)≤_ at cap;omega
  · intro x hx
    have half:x/2<q*q:=by omega
    have pos:0<q:=Nat.pos_of_ne_zero (fun h=>by simp [h] at half)
    let j:Fin q:=⟨(x/2)/q,(Nat.div_lt_iff_lt_mul pos).2 half⟩
    let i:Fin q:=⟨(x/2)%q,Nat.mod_lt _ pos⟩
    have index:j.val*q+i.val=x/2:=by dsimp [j,i];rw [Nat.mul_comm];exact Nat.div_add_mod _ _
    have val:=absolute i j;rw [index] at val
    by_cases parity:x%2=0
    · have eq:x=2*(x/2):=by omega
      have repr:(NLAPolynomialDegree.readComplex a.memory ptr (x/2)).re=a.memory (ptr+x):=by change a.memory (ptr+2*(x/2))=_;rw [←eq]
      rw [←repr];exact (Complex.abs_re_le_norm _).trans val
    · have eq:x=2*(x/2)+1:=by omega
      have repr:(NLAPolynomialDegree.readComplex a.memory ptr (x/2)).im=a.memory (ptr+x):=by
        change a.memory (ptr+2*(x/2)+1)=_;congr 1;omega
      rw [←repr];exact (Complex.abs_im_le_norm _).trans val
end NLARootBatch.MomentConstruction
end
