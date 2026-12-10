module

public import SpectralRegularisation.Implementation.RootOccurrenceAlignmentWork

@[expose] public section

/-! Counts of root occurrences shared by three independently ordered shells.
The matching is ghost data derived from exact polynomial factorizations;
no runtime root list, trace or matching oracle is supplied. Reuses Mathlib's
finite-set union/intersection cardinality identity, finite-cardinality bound,
and norm-of-a-finite-sum inequality, under the pinned Apache 2.0 provenance. -/
noncomputable section
namespace NLARootShellMass
open Polynomial NLARootOccurrenceAlignment
open scoped BigOperators

theorem triple_intersection_card (m : ℕ) (A B C : Finset (Fin m)) :
    A.card+B.card+C.card ≤ 2*m+(A∩B∩C).card := by
  have hAB:=Finset.card_union_add_card_inter A B
  have hABC:=Finset.card_union_add_card_inter (A∩B) C
  have huAB : (A∪B).card ≤ m := by simpa using Finset.card_le_univ (A∪B)
  have huABC : ((A∩B)∪C).card ≤ m := by simpa using Finset.card_le_univ ((A∩B)∪C)
  omega

theorem predicate_triple_card {m : ℕ} (a : Fin m → ℂ) (P Q R : ℂ → Prop) :
    Nat.card {i : Fin m // P (a i)}+Nat.card {i : Fin m // Q (a i)}+
      Nat.card {i : Fin m // R (a i)} ≤
      2*m+Nat.card {i : Fin m // P (a i) ∧ Q (a i) ∧ R (a i)} := by
  classical
  let A:Finset (Fin m):=Finset.univ.filter (fun i => P (a i))
  let B:Finset (Fin m):=Finset.univ.filter (fun i => Q (a i))
  let C:Finset (Fin m):=Finset.univ.filter (fun i => R (a i))
  have hA : Nat.card {i : Fin m // P (a i)}=A.card := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,A]
  have hB : Nat.card {i : Fin m // Q (a i)}=B.card := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,B]
  have hC : Nat.card {i : Fin m // R (a i)}=C.card := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,C]
  have hT : Nat.card {i : Fin m // P (a i) ∧ Q (a i) ∧ R (a i)}=(A∩B∩C).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    congr 1
    ext i
    simp only [A,B,C,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_inter,and_assoc]
  rw [hA,hB,hC,hT]
  exact triple_intersection_card m A B C

theorem occurrence_witness_card {m k : ℕ} (a : Fin m → ℂ) (P : ℂ → Prop)
    (f : Fin k → Fin m) (hf : Function.Injective f) (hP : ∀ j, P (a (f j))) :
    k ≤ Nat.card {i : Fin m // P (a i)} := by
  classical
  let g : Fin k → {i : Fin m // P (a i)} := fun j => ⟨f j,hP j⟩
  have hg : Function.Injective g := fun i j h => hf (congrArg Subtype.val h)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using Fintype.card_le_of_injective g hg

theorem aligned_three_count_lower {m k0 k1 k2 : ℕ} (p : ℂ[X]) (a b0 b1 b2 : Fin m → ℂ)
    (ha : p=∏ i, (X-C (a i))) (hb0 : p=∏ i, (X-C (b0 i)))
    (hb1 : p=∏ i, (X-C (b1 i))) (hb2 : p=∏ i, (X-C (b2 i)))
    (P0 P1 P2 : ℂ → Prop) (f0 : Fin k0 → Fin m) (f1 : Fin k1 → Fin m) (f2 : Fin k2 → Fin m)
    (hf0 : Function.Injective f0) (hf1 : Function.Injective f1) (hf2 : Function.Injective f2)
    (h0 : ∀ j, P0 (b0 (f0 j))) (h1 : ∀ j, P1 (b1 (f1 j))) (h2 : ∀ j, P2 (b2 (f2 j))) :
    k0+k1+k2 ≤ 2*m+Nat.card {i : Fin m // P0 (a i) ∧ P1 (a i) ∧ P2 (a i)} := by
  have c0 : k0 ≤ Nat.card {i : Fin m // P0 (a i)} := by
    rw [←root_predicate_card_eq p a b0 ha hb0 P0]
    exact occurrence_witness_card b0 P0 f0 hf0 h0
  have c1 : k1 ≤ Nat.card {i : Fin m // P1 (a i)} := by
    rw [←root_predicate_card_eq p a b1 ha hb1 P1]
    exact occurrence_witness_card b1 P1 f1 hf1 h1
  have c2 : k2 ≤ Nat.card {i : Fin m // P2 (a i)} := by
    rw [←root_predicate_card_eq p a b2 ha hb2 P2]
    exact occurrence_witness_card b2 P2 f2 hf2 h2
  have h:=predicate_triple_card a P0 P1 P2
  omega

theorem positive_common_occurrence {m : ℕ} (a : Fin m → ℂ) (P Q R : ℂ → Prop)
    (h : 0 < Nat.card {i : Fin m // P (a i) ∧ Q (a i) ∧ R (a i)}) :
    ∃ i, P (a i) ∧ Q (a i) ∧ R (a i) := by
  classical
  have hc : 0 < Fintype.card {i : Fin m // P (a i) ∧ Q (a i) ∧ R (a i)} := by
    simpa only [Nat.card_eq_fintype_card] using h
  obtain ⟨i⟩:=Fintype.card_pos_iff.mp hc
  exact ⟨i.val,i.property⟩

theorem all_roots_of_full_witness {m : ℕ} (p : ℂ[X]) (a b : Fin m → ℂ)
    (ha : p=∏ i, (X-C (a i))) (hb : p=∏ i, (X-C (b i))) (P : ℂ → Prop)
    (f : Fin m → Fin m) (hf : Function.Injective f) (hP : ∀ j, P (b (f j))) :
    ∀ i, P (a i) := by
  obtain ⟨g,hg,hPg⟩:=transport_injective_occurrences p a b ha hb P f hf hP
  intro i
  obtain ⟨j,rfl⟩:=Finite.surjective_of_injective hg i
  exact hPg j

def rootMean {m : ℕ} (a : Fin m → ℂ) : ℂ := (∑ i, a i)/(m:ℂ)

theorem mean_in_common_disk {m : ℕ} (a : Fin m → ℂ) (hm : 0 < m) (Y : ℂ) (R : ℝ)
    (hDisk : ∀ i, ‖a i-Y‖ ≤ R) : ‖rootMean a-Y‖ ≤ R := by
  have hmC : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hMean : rootMean a-Y=(∑ i, (a i-Y))/(m:ℂ) := by
    unfold rootMean
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [hmC] <;> ring
  rw [hMean,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ hmR).2
  calc
    _ ≤ ∑ i, ‖a i-Y‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin m, R := Finset.sum_le_sum (fun i _ => hDisk i)
    _ = R*(m:ℝ) := by simp [mul_comm]

end NLARootShellMass
end
