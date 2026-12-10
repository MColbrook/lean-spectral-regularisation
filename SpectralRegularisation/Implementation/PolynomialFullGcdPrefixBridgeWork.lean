module

public import SpectralRegularisation.Implementation.PolynomialFullGcdStepWork

@[expose] public section

/-! Pure bridges for an outer Euclidean loop's canonical-prefix invariant.
The imported interfaces are used without reading their theorem implementations.
There is no execution, allocation, inverse or runtime theorem in this module. -/
noncomputable section
namespace NLAPolynomialFullGcdPrefixBridge
open Polynomial NLAPolynomialHalfGcdAlgebra NLAPolynomialHalfGcdPrefix
 NLAPolynomialResultantPrefix NLAPolynomialFullGcdStep
variable {K : Type*} [Field K]

theorem partialTransform_divisor_cut (f g : K[X]) (hg : g≠0) :
 partialTransform g.natDegree f g=step (f/g) := by
 have hRemainder : (f%g).degree < (g.natDegree : WithBot ℕ) := by
   simpa only [degree_eq_natDegree hg] using degree_mod_lt f hg
 rw [partialTransform]
 split_ifs with hStop
 · rcases hStop with hZero|hSmall
   · exact False.elim (hg hZero)
   · omega
 · rw [partialTransform_of_degree_lt _ _ _ hRemainder,compose_identity_left]

theorem prefixWeight_divisor_cut (f g : K[X]) (hg : g≠0) :
 prefixWeight g.natDegree f g=
   (-1)^(f.natDegree*g.natDegree)*g.leadingCoeff^f.natDegree/f.leadingCoeff^g.natDegree := by
 have hRemainder : (f%g).degree < (g.natDegree : WithBot ℕ) := by
   simpa only [degree_eq_natDegree hg] using degree_mod_lt f hg
 rw [prefixWeight]
 split_ifs with hStop
 · rcases hStop with hZero|hSmall
   · exact False.elim (hg hZero)
   · omega
 · rw [prefixWeight_of_degree_lt _ _ _ hRemainder,mul_one]

theorem continuedTransform_eq_partial (f g : K[X]) (hd : (halfPair f g).2≠0) :
 continuedTransform f g=partialTransform (halfPair f g).2.natDegree f g := by
 have hSmall : (halfPair f g).2.natDegree≤(f.natDegree+1)/2 := by
   rcases half_second_stops f g with hZero|hSmall
   · exact False.elim (hd hZero)
   · omega
 have h := partialTransform_prefix (halfPair f g).2.natDegree ((f.natDegree+1)/2) hSmall f g
 change partialTransform (halfPair f g).2.natDegree f g=
   compose (partialTransform (halfPair f g).2.natDegree (halfPair f g).1 (halfPair f g).2)
     (halfTransform f g) at h
 rw [partialTransform_divisor_cut _ _ hd] at h
 exact h.symm

theorem continued_weight_eq_prefix (f g : K[X]) (hd : (halfPair f g).2≠0) :
 prefixWeight (halfPair f g).2.natDegree f g=
   prefixWeight ((f.natDegree+1)/2) f g*
     ((-1)^((halfPair f g).1.natDegree*(halfPair f g).2.natDegree)*
       (halfPair f g).2.leadingCoeff^(halfPair f g).1.natDegree/
       (halfPair f g).1.leadingCoeff^(halfPair f g).2.natDegree) := by
 have hSmall : (halfPair f g).2.natDegree≤(f.natDegree+1)/2 := by
   rcases half_second_stops f g with hZero|hSmall
   · exact False.elim (hd hZero)
   · omega
 have h := prefixWeight_composition (halfPair f g).2.natDegree ((f.natDegree+1)/2) hSmall f g
 change prefixWeight (halfPair f g).2.natDegree f g=
   prefixWeight ((f.natDegree+1)/2) f g*
     prefixWeight (halfPair f g).2.natDegree (halfPair f g).1 (halfPair f g).2 at h
 rw [prefixWeight_divisor_cut _ _ hd] at h
 exact h

theorem continued_cut_le (cut : ℕ) (C D : K[X])
 (hDegree : C.natDegree≤cut) (hd : (halfPair C D).2≠0) :
 (halfPair C D).2.natDegree≤cut := by
 have h := continued_size_lt C D hd
 change (halfPair C D).2.natDegree<C.natDegree at h
 omega

theorem continuedTransform_global_prefix (cut : ℕ) (f g C D : K[X]) (R : Transform K)
 (hR : R=partialTransform cut f g) (hPair : act R f g=(C,D))
 (hDegree : C.natDegree≤cut) (hd : (halfPair C D).2≠0) :
 compose (continuedTransform C D) R=partialTransform (halfPair C D).2.natDegree f g := by
 have hSmall := continued_cut_le cut C D hDegree hd
 have h := partialTransform_prefix (halfPair C D).2.natDegree cut hSmall f g
 have hCurrent : act (partialTransform cut f g) f g=(C,D) := by rw [←hR];exact hPair
 rw [hCurrent] at h
 change partialTransform (halfPair C D).2.natDegree f g=
   compose (partialTransform (halfPair C D).2.natDegree C D) (partialTransform cut f g) at h
 rw [←continuedTransform_eq_partial C D hd,←hR] at h
 exact h.symm

theorem continued_weight_global_prefix (cut : ℕ) (f g C D : K[X]) (R : Transform K)
 (hR : R=partialTransform cut f g) (hPair : act R f g=(C,D))
 (hDegree : C.natDegree≤cut) (hd : (halfPair C D).2≠0) :
 prefixWeight (halfPair C D).2.natDegree f g=
   (prefixWeight cut f g*prefixWeight ((C.natDegree+1)/2) C D)*
     ((-1)^((halfPair C D).1.natDegree*(halfPair C D).2.natDegree)*
       (halfPair C D).2.leadingCoeff^(halfPair C D).1.natDegree/
       (halfPair C D).1.leadingCoeff^(halfPair C D).2.natDegree) := by
 have hSmall := continued_cut_le cut C D hDegree hd
 have h := prefixWeight_composition (halfPair C D).2.natDegree cut hSmall f g
 have hCurrent : act (partialTransform cut f g) f g=(C,D) := by rw [←hR];exact hPair
 rw [hCurrent] at h
 change prefixWeight (halfPair C D).2.natDegree f g=
   prefixWeight cut f g*prefixWeight (halfPair C D).2.natDegree C D at h
 rw [continued_weight_eq_prefix C D hd] at h
 simpa only [mul_assoc] using h

end NLAPolynomialFullGcdPrefixBridge
