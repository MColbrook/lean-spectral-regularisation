module

/- Attributed source port of BatchedCoreStoppedAlgebraWork; original pinned source SHA256 1a2c637cb27d6b40cd1952e86269bfb95745ff6845be67d5d95fa7a6e7391ad2. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedDataWork

@[expose] public section

/-! Source identity for the physical even/odd channel order of CrossPacking47.
The low/high product identity is reused from the attributed BJMS2017 core;
the new bridge concerns its actually stored interleaved channel layout. -/
noncomputable section
namespace NLAFFTClientBatchedCoreStoppedAlgebra
open Polynomial NLABatchedPolynomialSplit
open scoped BigOperators

def flatLeft (h : ℕ) (V : ℕ → ℕ → Polynomial ℂ) (row channel : ℕ) : Polynomial ℂ :=
  if channel%2=0 then low h (V row (channel/2)) else high h (V row (channel/2))

def flatRight (h : ℕ) (W : ℕ → ℕ → Polynomial ℂ) (row channel : ℕ) : Polynomial ℂ :=
  if channel%2=0 then high h (W row (channel/2)) else low h (W row (channel/2))

def weightedTruncated (alpha g N shift : ℕ) (U : ℕ → Polynomial ℂ)
    (V W : ℕ → ℕ → Polynomial ℂ) (col : ℕ) : Polynomial ℂ :=
  X^shift*∑ a∈Finset.range alpha,U a*((∑ t∈Finset.range g,V a t*W col t)%ₘX^N)

def weightedLower (alpha g h shift : ℕ) (U : ℕ → Polynomial ℂ)
    (V W : ℕ → ℕ → Polynomial ℂ) (col : ℕ) : Polynomial ℂ :=
  X^shift*∑ a∈Finset.range alpha,U a*(∑ t∈Finset.range g,low h (V a t)*low h (W col t))

theorem sum_interleaved (g : ℕ) (f : ℕ → Polynomial ℂ) :
    (∑ t∈Finset.range (2*g),f t)=∑ t∈Finset.range g,(f (2*t)+f (2*t+1)) := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [show 2*(g+1)=2*g+2 by omega,Finset.sum_range_add,ih,Finset.sum_range_succ]
    simp [Finset.sum_range_succ]

theorem flat_values (h t : ℕ) (V W : ℕ → ℕ → Polynomial ℂ) (a col : ℕ) :
    flatLeft h V a (2*t)=low h (V a t) ∧
      flatLeft h V a (2*t+1)=high h (V a t) ∧
      flatRight h W col (2*t)=high h (W col t) ∧
      flatRight h W col (2*t+1)=low h (W col t) := by
  have h0 : (2*t)%2=0 := by omega
  have h1 : (2*t+1)%2=1 := by omega
  have hd0 : (2*t)/2=t := by omega
  have hd1 : (2*t+1)/2=t := by omega
  simp [flatLeft,flatRight,h0,h1,hd0,hd1]

theorem flat_cross_sum (g h : ℕ) (V W : ℕ → ℕ → Polynomial ℂ) (a col : ℕ) :
    (∑ t∈Finset.range (2*g),flatLeft h V a t*flatRight h W col t)=
      ∑ t∈Finset.range g,(low h (V a t)*high h (W col t)+high h (V a t)*low h (W col t)) := by
  rw [sum_interleaved]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨h0,h1,h2,h3⟩:=flat_values h t V W a col
  rw [h0,h1,h2,h3]

theorem range_product_split (g h : ℕ) (p q : ℕ → Polynomial ℂ) :
    (∑ t∈Finset.range g,p t*q t)%ₘX^(2*h)=
      (∑ t∈Finset.range g,low h (p t)*low h (q t))+
        X^h*((∑ t∈Finset.range g,(low h (p t)*high h (q t)+high h (p t)*low h (q t)))%ₘX^h) := by
  rw [sum_modByMonic]
  simp_rw [show 2*h=h+h by omega,product_mod_split]
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←sum_modByMonic]

theorem weighted_split (alpha g h shift : ℕ) (U : ℕ → Polynomial ℂ)
    (V W : ℕ → ℕ → Polynomial ℂ) (col : ℕ) :
    weightedTruncated alpha g (2*h) shift U V W col=
      weightedLower alpha g h shift U V W col+
        weightedTruncated alpha (2*g) h (shift+h) U (flatLeft h V) (flatRight h W) col := by
  unfold weightedTruncated weightedLower
  simp_rw [range_product_split,flat_cross_sum,mul_add]
  rw [Finset.sum_add_distrib,mul_add,pow_add,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  ring

end NLAFFTClientBatchedCoreStoppedAlgebra
