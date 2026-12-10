module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheProductWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open Matrix NLARootBatch.Packed
open scoped BigOperators

/-- Masking the high output rows before forming the Gram matrix removes their contribution even on a low input column. -/
def lowRows (d:ℕ) (R:ℕ→ℕ→ℂ) (k j:ℕ):ℂ:=if d≤k then R k j else 0
def trailingEntries (d:ℕ) (R:ℕ→ℕ→ℂ) (i j:ℕ):ℂ:=R (d+i) (d+j)

theorem low_gram_exact (d n:ℕ) (hd:d≤n) (R:ℕ→ℕ→ℂ) (i j:ℕ):
    gramEntry (lowRows d R) n (d+i) (d+j)=gramEntry (trailingEntries d R) (n-d) i j:=by
  unfold gramEntry
  conv_lhs => rw [show n=d+(n-d) by omega,Finset.sum_range_add]
  have vanish:(∑ k∈Finset.range d,star (lowRows d R k (d+i))*lowRows d R k (d+j))=0:=by
    apply Finset.sum_eq_zero
    intro k hk;have less:=Finset.mem_range.mp hk;simp [lowRows,Nat.not_le.mpr less]
  rw [vanish,zero_add]
  apply Finset.sum_congr rfl
  intro k hk;simp [lowRows,trailingEntries]

def tailMatrix (d n:ℕ) (R:ℕ→ℕ→ℂ):Matrix (Fin (n-d)) (Fin (n-d)) ℂ:=fun a b=>R (d+a.val) (d+b.val)

theorem actual_tail_gram {d n:ℕ} (hd:d≤n) (R:ℕ→ℕ→ℂ) (i j:Fin (n-d)):
    gramEntry (lowRows d R) n (d+i.val) (d+j.val)=((tailMatrix d n R)ᴴ*(tailMatrix d n R)) i j:=by
  rw [low_gram_exact d n hd]
  exact gram_entry_eq_inner (tailMatrix d n R) _ (fun _ _=>rfl) i j

def tailOrder (q:ℕ):ℕ:=2+(q-2)
def paddedTail (q d:ℕ) (R:ℕ→ℕ→ℂ) (i j:ℕ):ℂ:=if i<q ∧ j<q then R (d+i) (d+j) else 0

theorem padded_inside {q i j:ℕ} (hi:i<q) (hj:j<q):j*tailOrder q+i=j*q+i:=by
  by_cases h:2≤q
  · have eq:tailOrder q=q:=by unfold tailOrder;omega
    rw [eq]
  · have z:j=0:=by omega
    simp [z]

theorem padded_outside {q i j:ℕ} (hi:i<tailOrder q) (hj:j<tailOrder q)
    (h:¬(i<q ∧ j<q)):q*q≤j*tailOrder q+i:=by
  by_cases large:2≤q
  · have eq:tailOrder q=q:=by unfold tailOrder;omega
    rw [eq] at hi hj;exact False.elim (h ⟨hi,hj⟩)
  · interval_cases q
    · simp
    · simp [tailOrder] at *;omega

theorem padded_gram_value {q d i j:ℕ} (R:ℕ→ℕ→ℂ) (hi:i<q) (hj:j<q):
    gramEntry (paddedTail q d R) (tailOrder q) i j=gramEntry (trailingEntries d R) q i j:=by
  have order:q≤tailOrder q:=by unfold tailOrder;omega
  unfold gramEntry
  conv_lhs => rw [show tailOrder q=q+(tailOrder q-q) by omega,Finset.sum_range_add]
  have tail:(∑ k∈Finset.range (tailOrder q-q),star (paddedTail q d R (q+k) i)*paddedTail q d R (q+k) j)=0:=by
    apply Finset.sum_eq_zero;intro k _;simp [paddedTail]
  rw [tail,add_zero]
  apply Finset.sum_congr rfl
  intro k hk;simp [paddedTail,trailingEntries,Finset.mem_range.mp hk,hi,hj]
end NLARootBatch.MomentConstruction
end
