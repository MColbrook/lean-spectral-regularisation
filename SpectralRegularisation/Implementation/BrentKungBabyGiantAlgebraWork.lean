module

public import SpectralRegularisation.Implementation.BrentKungLaurentAlgebraWork

@[expose] public section

noncomputable section
namespace NLABrentKungBabyGiantAlgebra
open Polynomial NLABrentKungPowerTableAlgebra
variable {K : Type*} [Field K]

theorem pow_reduced_base (M s : K[X]) (j : ℕ) (hM : M≠0) :
    ((s%M)^j)%M=(s^j)%M := by
  have hIdem : (s%M)%M=s%M := (mod_eq_self_iff hM).mpr (degree_mod_lt _ hM)
  induction j with
  | zero => simp only [pow_zero]
  | succ j ih =>
    rw [pow_succ,Polynomial.mul_mod,ih,hIdem,←Polynomial.mul_mod,←pow_succ]

/-- The second actually generated table may use the stored reduced k-th
power as its base, rather than an unbounded formal polynomial s^k. -/
theorem powerResidue_reduced_base (M s : K[X]) (k j : ℕ) (hM : M≠0) :
    powerResidue M (powerResidue M s k) j=powerResidue M (s^k) j := by
  exact pow_reduced_base M (s^k) j hM

theorem baby_giant_pairing_reduced_base (e k a j : ℕ) (s M : K[X]) (he : 0<e)
    (hM : M.Monic) (hDegree : M.natDegree=e) :
    NLABrentKungTraceFunctional.traceFunctional M (s^(a+k*j))=
      ∑ i∈Finset.range e,(powerResidue M s a).coeff i*
        (NLABrentKungLaurentAlgebra.laurentRow e
          ((M.derivative*powerResidue M (powerResidue M s k) j)%M) M).coeff i := by
  rw [powerResidue_reduced_base M s k j hM.ne_zero]
  exact NLABrentKungLaurentAlgebra.baby_giant_pairing e k a j s M he hM hDegree

end NLABrentKungBabyGiantAlgebra
