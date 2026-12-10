module

public import SpectralRegularisation.Implementation.DerivativeMedianFilterWork
public import Mathlib.Tactic

@[expose] public section

/-! AI mathematical termination of the exact squared-distance filter recursion.
The source disk geometry is explicit; no executed annulus controller or cost is
asserted. One occurrence label is retained throughout, including repeated values. -/
noncomputable section
namespace NLAMedianFilterTermination
open NLACoordinateMedian NLAMedianDiskFilter NLADerivativeMedianFilter
open NLADerivativeCommonCentreCanonical

theorem pow_two_mul_le (size : ℕ → ℕ) (K : ℕ) :
    (∀ k<K, size (k+1)≤size k/2) → 2^K*size K≤size 0 := by
  induction K with
  | zero => intro _; simp
  | succ K ih =>
    intro h
    have hp:=ih (by intro k hk; exact h k (by omega))
    have hs : 2*size (K+1)≤size K := by have :=h K (by omega); omega
    calc
      2^(K+1)*size (K+1)=2^K*(2*size (K+1)) := by ring
      _≤2^K*size K := Nat.mul_le_mul_left _ hs
      _≤size 0 := hp

theorem halving_budget_zero (size : ℕ → ℕ)
    (h : ∀ k<Nat.clog 2 (size 0)+1, size (k+1)≤size k/2) :
    size (Nat.clog 2 (size 0)+1)=0 := by
  have hp:=pow_two_mul_le size _ h
  have hc : size 0≤2^Nat.clog 2 (size 0) := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mp le_rfl
  have hpow : 0<2^Nat.clog 2 (size 0) := by positivity
  have hlt : size 0<2^(Nat.clog 2 (size 0)+1) := by rw [pow_succ]; omega
  by_contra hz
  have hpos : 1≤size (Nat.clog 2 (size 0)+1) := by omega
  have hm : 2^(Nat.clog 2 (size 0)+1)≤2^(Nat.clog 2 (size 0)+1)*size (Nat.clog 2 (size 0)+1) := by
    simpa using Nat.mul_le_mul_left (2^(Nat.clog 2 (size 0)+1)) hpos
  omega

structure SourceDisk where
  Y : ℂ
  R : ℝ
  r0 : ℝ

def states {α : Type*} (values : α → ℂ) (initial : List α) (eta s : ℝ)
    (disks : ℕ → SourceDisk) : ℕ → List α
  | 0 => initial
  | k+1 => filterDisk values (disks k).Y (s*(disks k).R+eta/(100*s))
      (states values initial eta s disks k)

def Admissible {α : Type*} (F : Polynomial ℂ) (l : ℕ) (values : α → ℂ)
    (initial : List α) (eta s : ℝ) (disks : ℕ → SourceDisk) (k : ℕ) : Prop :=
  0≤(disks k).R ∧ l+1≤rootDiskCount F (disks k).Y (disks k).R ∧
    50*eta<(disks k).r0 ∧ s*(disks k).R≤(disks k).r0/100 ∧
    (disks k).r0/3<‖(disks k).Y-centre ((states values initial eta s disks k).map values)‖

theorem source_halving_cannot_continue {α : Type*} (F : Polynomial ℂ) (l : ℕ)
    (hHalf : F.natDegree≤2*l) (hlt : l<F.natDegree)
    (values : α → ℂ) (initial : List α) (eta s : ℝ)
    (heta : 0<eta) (hs : 1≤s) (hScale : 2*((F.natDegree-l:ℕ):ℝ)+2≤s)
    (hApprox : ∀ z : ℂ, ((Polynomial.derivative)^[l] F).IsRoot z →
      ∃ i∈initial, ‖values i-z‖≤eta/(100*s))
    (disks : ℕ → SourceDisk) :
    ∃ k<Nat.clog 2 initial.length+1, ¬Admissible F l values initial eta s disks k := by
  classical
  obtain ⟨z,i,hi,hz,hMatch,hFixed⟩ := common_matched_filter F l hHalf hlt values initial eta s heta hs hScale hApprox
  by_contra h
  push Not at h
  let K:=Nat.clog 2 initial.length+1
  have hRet : ∀ n, n≤K → i∈states values initial eta s disks n := by
    intro n
    induction n with
    | zero => intro _; exact hi
    | succ n ih =>
      intro hn
      have hprev:=ih (by omega)
      obtain ⟨hR0,hCount,hr0,hR,hMove⟩ := h n (by change n<K; omega)
      have hstep:=hFixed _ hprev (disks n).Y (disks n).R (disks n).r0 hR0 hCount hr0 hR hMove
      exact hstep.1
  have hHalve : ∀ n<K, (states values initial eta s disks (n+1)).length≤
      (states values initial eta s disks n).length/2 := by
    intro n hn
    obtain ⟨hR0,hCount,hr0,hR,hMove⟩ := h n hn
    exact (hFixed _ (hRet n (by omega)) (disks n).Y (disks n).R (disks n).r0 hR0 hCount hr0 hR hMove).2
  have hZero : (states values initial eta s disks K).length=0 :=
    halving_budget_zero (fun n=>(states values initial eta s disks n).length) hHalve
  have hPos:=List.length_pos_of_mem (hRet K le_rfl)
  omega

end NLAMedianFilterTermination
end
