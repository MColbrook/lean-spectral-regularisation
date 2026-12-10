module

public import SpectralRegularisation.Implementation.RootRepeatedPoleExponentWork

@[expose] public section
noncomputable section
namespace NLARootIndividualReference
theorem repeated_core_margin (n L : ℕ) (hn : 2≤n) (hL : 1≤L) :
    let g:=L*(n*(n-1))+4+2*(n*(n-1))
    2+2*repeatedBasisBits n L g≤(256*n*L)^8 :=by
  obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le hn
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le hL
  dsimp only [repeatedBasisBits]
  rw [show 2+a-1=1+a by omega]
  ring_nf
  omega
theorem repeated_adjusted_core (p : NLARootLocalStagePotential.Parameters) :
    let M:=(2:ℝ)^repeatedBasisBits p.n p.L (oldGapExponent p)
    4*M*M≤NLARootLocalStagePotential.H p :=by
  intro M
  have bound:=pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (repeated_core_margin _ _ p.order p.level_positive)
  change 4*M*M≤(2:ℝ)^((256*p.n*p.L)^8)
  apply le_trans _ bound
  change _≤(2:ℝ)^(2+2*repeatedBasisBits p.n p.L (oldGapExponent p))
  rw [pow_add (2:ℝ) 2,show 2*repeatedBasisBits p.n p.L (oldGapExponent p)=
      repeatedBasisBits p.n p.L (oldGapExponent p)+repeatedBasisBits p.n p.L (oldGapExponent p) by omega,pow_add]
  dsimp only [M]
  ring_nf
  exact le_rfl
end NLARootIndividualReference
end
