module

/- Attributed higher-client port of ReferenceCauchyPencilTableMemoryWork; original guarded
source SHA256 a45d046e566fc44a1b5bacba0c23ff51fcc765706ce2255e2de1b65617417ca0. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilTableEntryCallWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilTableMemory
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAReferenceCauchyPencilLayout

theorem rank_lt (k row column : ℕ) (hr : row<k) (hc : column<k) : row*k+column<k*k := by
  have hh:=Nat.mul_le_mul_right k (show row+1≤k by omega)
  nlinarith

theorem flat_entry (k row column node : ℕ) :
    NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column node=node*(k*k)+(row*k+column) := by
  unfold NLAReferenceCauchyPencilEntry.matrixEntryIndex
  ring

theorem separate_ranks (M p q a b : ℕ) (hpq : p<q) (hq : q<M) :
    a*M+p≠b*M+q := by
  intro he
  by_cases hab : a≤b
  · have hm:=Nat.mul_le_mul_right M hab
    omega
  · have hm:=Nat.mul_le_mul_right M (show b+1≤a by omega)
    nlinarith

theorem old_word_separate (k row column node oldNode p B : ℕ)
    (hr : row<k) (hc : column<k) (hp : p<row*k+column) :
    B+2*(oldNode*(k*k)+p)≠B+2*NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column node ∧
    B+2*(oldNode*(k*k)+p)≠B+2*NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column node+1 ∧
    B+2*(oldNode*(k*k)+p)+1≠B+2*NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column node ∧
    B+2*(oldNode*(k*k)+p)+1≠B+2*NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column node+1 := by
  have hn:=separate_ranks (k*k) p (row*k+column) oldNode node hp (rank_lt k row column hr hc)
  rw [flat_entry]
  omega

theorem word_end_before_p0 (n k B node p : ℕ) (hj : node<samples n) (hp : p<k*k) :
    B+2*(node*(k*k)+p+1)≤p0Base n k B := by
  have ha : node*(k*k)+p+1≤(node+1)*(k*k) := by nlinarith
  have hb:=Nat.mul_le_mul_right (k*k) (show node+1≤samples n by omega)
  have hc:=Nat.mul_le_mul_right (k*k) (show samples n≤samples n+1 by omega)
  unfold p0Base matrixGapEnd
  nlinarith

theorem p0_end_before_left (n k B : ℕ) : p0Base n k B+2*samples n≤gatherLeft n k B := by
  unfold gatherLeft evaluationBase
  omega

theorem old_entry_unchanged (radix n k row column lambda left right B ticks p node : ℕ)
    (initial final : MachineState)
    (o : NLAFFTClientReferenceCauchyPencilScalarEntry.RootOutput radix n k row column lambda left right B ticks initial final)
    (hr : row<k) (hc : column<k) (hp : p<row*k+column) (hj : node<samples n) :
    readComplex final.memory B (node*(k*k)+p)=readComplex initial.memory B (node*(k*k)+p) := by
  have hRank:=rank_lt k row column hr hc
  have he:=word_end_before_p0 n k B node p hj (by omega)
  have hl:=p0_end_before_left n k B
  have hw : ∀ bit : ℕ,bit<2 →
      final.memory (B+2*(node*(k*k)+p)+bit)=initial.memory (B+2*(node*(k*k)+p)+bit) := by
    intro bit hbit
    apply o.stableFrame _ (by omega)
    intro j _
    have hs:=old_word_separate k row column j node p B hr hc hp
    omega
  apply Complex.ext <;> simp only [readComplex]
  · simpa only [Nat.add_zero] using hw 0 (by decide)
  · exact hw 1 (by decide)

theorem p0_unchanged (radix n k row column lambda left right B ticks node : ℕ)
    (initial final : MachineState)
    (o : NLAFFTClientReferenceCauchyPencilScalarEntry.RootOutput radix n k row column lambda left right B ticks initial final)
    (hr : row<k) (hc : column<k) (hj : node<samples n) :
    readComplex final.memory (p0Base n k B) node=readComplex initial.memory (p0Base n k B) node := by
  have hl:=p0_end_before_left n k B
  have hw : ∀ bit : ℕ,bit<2 →
      final.memory (p0Base n k B+2*node+bit)=initial.memory (p0Base n k B+2*node+bit) := by
    intro bit hbit
    apply o.stableFrame _ (by omega)
    intro j hJ
    have he:=word_end_before_p0 n k B j (row*k+column) hJ (rank_lt k row column hr hc)
    rw [←flat_entry] at he
    omega
  apply Complex.ext <;> simp only [readComplex]
  · simpa only [Nat.add_zero] using hw 0 (by decide)
  · exact hw 1 (by decide)

end NLAFFTClientReferenceCauchyPencilTableMemory
