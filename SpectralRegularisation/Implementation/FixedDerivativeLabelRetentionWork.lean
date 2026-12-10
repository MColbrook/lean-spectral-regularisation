module

public import SpectralRegularisation.Implementation.CanonicalRootCountTransportWork
public import SpectralRegularisation.Implementation.MedianDiskFilterWork
public import SpectralRegularisation.Implementation.MedianFilterTerminationWork

@[expose] public section

/-! One derivativezero and occurrence label are chosen before ALL finite
histories. Every recurrence/admissibility hypothesis is bounded by the number
of produced filters. Repeated values and repeated labels are allowed.
The approximation premise is the genuine earlier derivative-root output model;
no new runtime root, minimizer, median, future-query or match oracle is asserted. -/
noncomputable section
set_option autoImplicit false
namespace NLAFixedDerivativeLabelRetention
open Polynomial NLACanonicalRootCountTransport NLAMedianDiskFilter NLACoordinateMedian
open scoped BigOperators

theorem finite_filter_prefix_subset {α : Type*} (values : α→ℂ) (initial : List α)
    (K : ℕ) (lists : ℕ→List α) (Y : ℕ→ℂ) (t : ℕ→ℝ)
    (hStart : lists 0=initial)
    (hNext : ∀ j,j<K → lists (j+1)=filterDisk values (Y j) (t j) (lists j)) :
    ∀ n,n≤K → lists n⊆initial := by
  intro n
  induction n with
  | zero => intro _;rw [hStart]
  | succ n ih =>
    intro hn i hi
    rw [hNext n (by omega)] at hi
    simp only [filterDisk,List.mem_filter] at hi
    exact ih (by omega) hi.1

theorem finite_filter_median_norm_bound {α : Type*} (values : α→ℂ) (initial : List α)
    (K : ℕ) (lists : ℕ→List α) (Y : ℕ→ℂ) (t : ℕ→ℝ)
    (hStart : lists 0=initial)
    (hNext : ∀ j,j<K → lists (j+1)=filterDisk values (Y j) (t j) (lists j))
    (hNorm : ∀ i∈initial,‖values i‖≤2) (n : ℕ) (hn : n≤K)
    (hNonempty : 0<(lists n).length) : ‖centre ((lists n).map values)‖≤3 := by
  exact NLADerivativeMedianFilter.retained_centre_norm_le_three values initial (lists n)
    hNonempty (finite_filter_prefix_subset values initial K lists Y t hStart hNext n hn) hNorm

theorem exists_label_retained_through_finite_filters {α : Type*} (F : ℂ[X]) (m ell : ℕ)
    (hDegree : F.natDegree=m) (hMonic : F.Monic)
    (hHalf : m≤2*ell) (hlt : ell<m) (eta scale : ℝ)
    (heta : 0<eta) (hs : 1≤scale) (hScale : 2*((m-ell:ℕ):ℝ)+2≤scale)
    (values : α→ℂ) (initial : List α)
    (hApprox : ∀ z : ℂ, ((Polynomial.derivative)^[ell] F).IsRoot z →
      ∃ i∈initial, ‖values i-z‖≤eta/(100*scale)) :
    ∃ z : ℂ, ∃ i : α, i∈initial ∧
      ((Polynomial.derivative)^[ell] F).IsRoot z ∧ ‖values i-z‖≤eta/(100*scale) ∧
      ∀ a : Fin m→ℂ, F=∏ j,(X-C (a j)) → ∀ K : ℕ,
      ∀ lists : ℕ→List α, ∀ Y : ℕ→ℂ, ∀ R r0 : ℕ→ℝ,
        lists 0=initial →
        (∀ j,j<K → lists (j+1)=filterDisk values (Y j)
          (scale*R j+eta/(100*scale)) (lists j)) →
        (∀ j,j<K → 0≤R j ∧ ell<Nat.card {k : Fin m // ‖a k-Y j‖≤R j} ∧
          50*eta<r0 j ∧ scale*R j≤r0 j/100 ∧
          r0 j/3<‖Y j-centre ((lists j).map values)‖) →
        (∀ n,n≤K → i∈lists n ∧ 0<(lists n).length ∧
          2^n*(lists n).length ≤ initial.length) ∧ K≤Nat.clog 2 initial.length := by
  obtain ⟨z,i,hi,hz,hMatch,hCommon⟩:=exists_fixed_derivative_label F m ell hDegree hMonic
    hHalf hlt scale (eta/(100*scale)) hScale values initial hApprox
  refine ⟨z,i,hi,hz,hMatch,?_⟩
  intro a ha K lists Y R r0 hStart hNext hAdmissible
  have hStep (j : ℕ) (hj : j<K) (hLabel : i∈lists j) :
      i∈lists (j+1) ∧ (lists (j+1)).length≤(lists j).length/2 := by
    obtain ⟨hR0,hCount,hLarge,hRadius,hMove⟩:=hAdmissible j hj
    have hCapture:=hCommon a ha (Y j) (R j) hR0 hCount
    rw [hNext j hj]
    exact source_filter_step values (lists j) i hLabel z (Y j) eta scale (R j) (r0 j)
      heta hs hR0 hLarge hRadius hMove hMatch hCapture
  have hRet : ∀ n,n≤K → i∈lists n := by
    intro n
    induction n with
    | zero => intro _;simpa only [hStart] using hi
    | succ n ih =>
      intro hn
      exact (hStep n (by omega) (ih (by omega))).1
  constructor
  · intro n hn
    have hLabel:=hRet n hn
    refine ⟨hLabel,List.length_pos_of_mem hLabel,?_⟩
    have hHalve : ∀ j,j<n → (lists (j+1)).length≤(lists j).length/2 := by
      intro j hj
      exact (hStep j (by omega) (hRet j (by omega))).2
    have hBound:=NLAMedianFilterTermination.pow_two_mul_le (fun j=>(lists j).length) n hHalve
    simpa only [hStart] using hBound
  · by_contra h
    have hBudget : Nat.clog 2 initial.length+1≤K := by omega
    have hZero : (lists (Nat.clog 2 initial.length+1)).length=0 := by
      have h:=NLAMedianFilterTermination.halving_budget_zero (fun j=>(lists j).length) (by
        intro j hj
        simp only [hStart] at hj
        exact (hStep j (by omega) (hRet j (by omega))).2)
      simpa only [hStart] using h
    have hPositive:=List.length_pos_of_mem (hRet _ hBudget)
    omega

end NLAFixedDerivativeLabelRetention
end
