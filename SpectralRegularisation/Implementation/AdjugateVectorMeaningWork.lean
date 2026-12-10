module

public import SpectralRegularisation.Implementation.AdjugateVectorWordsWork

@[expose] public section

namespace NLAAdjugateVectorMeaning
open NLAAdjugateMinorAlgebra NLAAdjugateVectorLayout

theorem adjugate_value_preserved (k output q : ℕ) (initial memory : ℕ→ℝ)
 (hq : q<k*k) (hm : ∀ x,x<rightBase k output → memory x=initial x) :
 readComplex memory output q=readComplex initial output q := by
 have hEnd:=adjugate_before_right k output
 apply Complex.ext
 · change memory (output+2*q)=initial (output+2*q)
   apply hm
   nlinarith
 · change memory (output+2*q+1)=initial (output+2*q+1)
   apply hm
   nlinarith

theorem column_value (k output col i : ℕ) (initial memory : ℕ→ℝ) (hi : i<k)
 (hc : ∀ i<k,∀ z<2,memory (rightBase k output+2*i+z)=initial (output+2*(i*k+col)+z)) :
 readComplex memory (rightBase k output) i=readComplex initial output (i*k+col) := by
 apply Complex.ext
 · change memory (rightBase k output+2*i)=initial (output+2*(i*k+col))
   simpa only [Nat.add_zero] using hc i hi 0 (by decide)
 · change memory (rightBase k output+2*i+1)=initial (output+2*(i*k+col)+1)
   exact hc i hi 1 (by decide)

theorem row_value (k output row j : ℕ) (initial memory : ℕ→ℝ) (hj : j<k)
 (hc : ∀ j<k,∀ z<2,memory (leftBase k output+2*j+z)=initial (output+2*(row*k+j)+z)) :
 readComplex memory (leftBase k output) j=readComplex initial output (row*k+j) := by
 apply Complex.ext
 · change memory (leftBase k output+2*j)=initial (output+2*(row*k+j))
   simpa only [Nat.add_zero] using hc j hj 0 (by decide)
 · change memory (leftBase k output+2*j+1)=initial (output+2*(row*k+j)+1)
   exact hc j hj 1 (by decide)

theorem whole_clock_bound (k ticks : ℕ)
 (ht : ticks≤1000*(k+1)^5+40*k+115) : ticks≤2000*(k+1)^5 := by
 nlinarith only [ht,Nat.zero_le k,Nat.zero_le (k^2),Nat.zero_le (k^3),Nat.zero_le (k^4),Nat.zero_le (k^5)]

end NLAAdjugateVectorMeaning
