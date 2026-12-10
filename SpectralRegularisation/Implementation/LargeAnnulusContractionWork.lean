module

public import SpectralRegularisation.Implementation.LargeAnnulusMassWork

@[expose] public section

/-! Consequences used between consecutive large-degree queries. Occurrences,
including repeated roots, are counted in Fin m. Reuses Mathlib's finite-set
union/intersection identity and the checked polynomial occurrence alignment.
This establishes the geometric contraction, not an executed search loop. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusContraction
open Polynomial DeterministicSpectralRegularisation NLAAnnulusTriageOutcome
  NLAAnnulusTargetCounts NLARootSplitNumerics NLARootShellMass
  NLARootOccurrenceAlignment NLALargeAnnulusMass
open scoped BigOperators

theorem predicate_two_card {m : ℕ} (a : Fin m → ℂ) (P Q : ℂ → Prop) :
    Nat.card {i : Fin m // P (a i)}+Nat.card {i : Fin m // Q (a i)} ≤
      m+Nat.card {i : Fin m // P (a i) ∧ Q (a i)} := by
  classical
  let A : Finset (Fin m):=Finset.univ.filter (fun i => P (a i))
  let B : Finset (Fin m):=Finset.univ.filter (fun i => Q (a i))
  have hA : Nat.card {i : Fin m // P (a i)}=A.card := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,A]
  have hB : Nat.card {i : Fin m // Q (a i)}=B.card := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,B]
  have hI : Nat.card {i : Fin m // P (a i) ∧ Q (a i)}=(A∩B).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    congr 1
    ext i
    simp only [A,B,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter]
  rw [hA,hB,hI]
  have hu : (A∪B).card ≤ m:=by simpa using Finset.card_le_univ (A∪B)
  have h:=Finset.card_union_add_card_inter A B
  omega

theorem positive_two_occurrence {m : ℕ} (a : Fin m → ℂ) (P Q : ℂ → Prop)
    (h : m < Nat.card {i : Fin m // P (a i)}+Nat.card {i : Fin m // Q (a i)}) :
    ∃ i, P (a i) ∧ Q (a i) := by
  classical
  have hCard:=predicate_two_card a P Q
  have hPos : 0 < Fintype.card {i : Fin m // P (a i) ∧ Q (a i)}:=by
    rw [←Nat.card_eq_fintype_card]
    omega
  obtain ⟨i⟩:=Fintype.card_pos_iff.mp hPos
  exact ⟨i.val,i.property⟩

theorem disk_shell_overlap_numerics (m n : ℕ) (hm : 200 < m)
    (hMass : 22*m ≤ 25*n) : m < n+(targetUpper m-targetLower m+2) := by
  obtain ⟨hG,hH⟩:=large_targets m hm
  rw [hG,hH]
  unfold upperCount lowerCount
  omega

theorem next_thin_shell_contracts {m B : ℕ} (hm : 200 < m)
    (p : ℂ[X]) (a b : Fin m → ℂ)
    (ha : p=∏ i, (X-C (a i))) (hb : p=∏ i, (X-C (b i)))
    (Y : ℂ) (r cap : ℝ) (hr : 0 < r) (s : MachineState)
    (hMass : 22*m ≤ 25*Nat.card {i : Fin m // ‖a i-Y‖ ≤ r/100})
    (hQuery : GeometricOutcome m B (targetLower m) (targetUpper m)
      (fun i => ‖b i-Y‖) cap s) (hThin : s.indices 3=0) :
    0 < s.registers 1 ∧ s.registers 1 ≤ r/50 := by
  obtain ⟨hLow,hOrder,hWidth,f,hf,hfShell⟩:=thin_shell_witness _ cap s hQuery hThin
  have hShellCard : targetUpper m-targetLower m+2 ≤
      Nat.card {i : Fin m // inShell s Y (a i)} := by
    rw [←root_predicate_card_eq p a b ha hb (inShell s Y)]
    exact occurrence_witness_card b (inShell s Y) f hf hfShell
  have hOverlap:=disk_shell_overlap_numerics m _ hm hMass
  obtain ⟨i,hi,hShell⟩:=positive_two_occurrence a (fun z => ‖z-Y‖ ≤ r/100)
    (inShell s Y) (by omega)
  have hLower : s.registers 0 ≤ r/100:=hShell.1.trans hi
  norm_num at hWidth
  exact ⟨hLow.trans_le hOrder,by nlinarith only [hWidth,hLower,hr]⟩

end NLALargeAnnulusContraction
end
