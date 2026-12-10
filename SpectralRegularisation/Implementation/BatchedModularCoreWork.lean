module

public import SpectralRegularisation.Implementation.BatchedPolynomialSplitWork

@[expose] public section

/-! The single recursive cross-term in BJMS2017 Figure1, with polynomial channels doubled at
each degree halving. This file proves its mathematical correctness. It supplies no RAM
trace, polynomial-matrix backend or cost certificate. Source: Bostan, Jeannerod, Mouilleron
and Schost (2017), doi:10.1137/16M1062855. -/
set_option autoImplicit false
noncomputable section
namespace NLABatchedModularCore
open Polynomial Matrix NLABatchedPolynomialSplit
open scoped BigOperators Classical
variable {K : Type*} [Field K] {α β : ℕ}

def truncatedGram {ι : Type} [Fintype ι] (N : ℕ)
    (V : Matrix (Fin α) ι K[X]) (W : Matrix (Fin β) ι K[X]) : Matrix (Fin α) (Fin β) K[X] :=
  fun l j => (∑ t,V l t*W j t) %ₘ X^N

def lowMatrix {ι : Type} (h : ℕ) (V : Matrix (Fin α) ι K[X]) : Matrix (Fin α) ι K[X] :=
  fun l t => low h (V l t)

def crossLeft {ι : Type} (h : ℕ) (V : Matrix (Fin α) ι K[X]) : Matrix (Fin α) (ι⊕ι) K[X] :=
  fun l => Sum.elim (fun t => low h (V l t)) (fun t => high h (V l t))

def crossRight {ι : Type} (h : ℕ) (W : Matrix (Fin β) ι K[X]) : Matrix (Fin β) (ι⊕ι) K[X] :=
  fun j => Sum.elim (fun t => high h (W j t)) (fun t => low h (W j t))

def weighted (U : Fin α → K[X]) (M : Matrix (Fin α) (Fin β) K[X]) : Fin β → K[X] :=
  fun j => ∑ l,U l*M l j

theorem sum_product_split {ι : Type} [Fintype ι] (h : ℕ) (p q : ι → K[X]) :
    (∑ t,p t*q t) %ₘ X^(h+h)=
      (∑ t,low h (p t)*low h (q t))+
      X^h*((∑ t,(low h (p t)*high h (q t)+high h (p t)*low h (q t))) %ₘ X^h) := by
  rw [sum_modByMonic]
  simp_rw [product_mod_split]
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  rw [←sum_modByMonic]

theorem cross_channels {ι : Type} [Fintype ι] (h : ℕ)
    (V : Matrix (Fin α) ι K[X]) (W : Matrix (Fin β) ι K[X]) (l : Fin α) (j : Fin β) :
    (∑ t : ι⊕ι,crossLeft h V l t*crossRight h W j t)=
      ∑ t : ι,(low h (V l t)*high h (W j t)+high h (V l t)*low h (W j t)) := by
  simp [crossLeft,crossRight,Fintype.sum_sum_type,Finset.sum_add_distrib]

theorem truncatedGram_split_entry {ι : Type} [Fintype ι] (h : ℕ)
    (V : Matrix (Fin α) ι K[X]) (W : Matrix (Fin β) ι K[X]) (l : Fin α) (j : Fin β) :
    truncatedGram (h+h) V W l j=
      (lowMatrix h V*(lowMatrix h W).transpose) l j+
      X^h*truncatedGram h (crossLeft h V) (crossRight h W) l j := by
  dsimp only [truncatedGram]
  rw [sum_product_split,cross_channels]
  rfl

theorem weighted_truncated_split {ι : Type} [Fintype ι] (h : ℕ)
    (U : Fin α → K[X]) (V : Matrix (Fin α) ι K[X]) (W : Matrix (Fin β) ι K[X]) :
    weighted U (truncatedGram (h+h) V W)=
      (fun j => weighted U (lowMatrix h V*(lowMatrix h W).transpose) j+
        X^h*weighted U (truncatedGram h (crossLeft h V) (crossRight h W)) j) := by
  funext j
  dsimp only [weighted]
  simp_rw [truncatedGram_split_entry,mul_add]
  rw [Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  ring

def core (depth h : ℕ) {ι : Type} [Fintype ι]
    (U : Fin α → K[X]) (V : Matrix (Fin α) ι K[X]) (W : Matrix (Fin β) ι K[X]) : Fin β → K[X] :=
  match depth with
  | 0 => weighted U (truncatedGram h V W)
  | d+1 =>
      let half := 2^d*h
      fun j => weighted U (lowMatrix half V*(lowMatrix half W).transpose) j+
        X^half*core d h U (crossLeft half V) (crossRight half W) j
termination_by depth

/-- Correct for every depth/degree and every finite channel set, including
zero dimensions. Choosing a fast stopping width and materializing each
polynomial-matrix product are separate algorithm/cost obligations. -/
theorem core_correct (depth h : ℕ) {ι : Type} [Fintype ι]
    (U : Fin α → K[X]) (V : Matrix (Fin α) ι K[X]) (W : Matrix (Fin β) ι K[X]) :
    core depth h U V W=weighted U (truncatedGram (2^depth*h) V W) := by
  induction depth generalizing ι with
  | zero => simp [core]
  | succ d ih =>
      simp only [core,ih]
      have hPow : 2^(d+1)*h=2^d*h+2^d*h := by ring
      rw [hPow]
      exact (weighted_truncated_split (2^d*h) U V W).symm

end NLABatchedModularCore

