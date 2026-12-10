module

public import SpectralRegularisation.Implementation.RootBatchOccupiedRInputsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.TriangularPreparation
open scoped BigOperators
open NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups

theorem successor_le_two_power (q : ℕ) : q+1 ≤ 2^q := by
  induction q with
  | zero => norm_num
  | succ q ih => rw [Nat.pow_succ]; omega

/-- Reuse mathlib's kernel-proved ceiling-log adjunction. -/
theorem binary_clog_successor_le (q : ℕ) : Nat.clog 2 (q+1) ≤ q :=
  Nat.clog_le_of_le_pow (successor_le_two_power q)

theorem directory_read_upper_le {n : ℕ} (levels : Fin n → ℕ) (g : Fin (groupCount levels))
    (rows : height levels g ≤ n) (width : runStart levels g+groupSize levels g ≤ n) :
    directoryReadUpper levels g ≤ 110+33*n+22*(2^groupLevel levels g) := by
  have start := binary_clog_successor_le (runStart levels g)
  have size := binary_clog_successor_le (groupSize levels g)
  have bits := binary_clog_successor_le (2^groupLevel levels g)
  have hgt := binary_clog_successor_le (height levels g)
  have level := binary_clog_successor_le (groupLevel levels g)
  have levelSize := successor_le_two_power (groupLevel levels g)
  unfold directoryReadUpper
  omega

theorem occupied_r_price_le {n : ℕ} (levels : Fin n → ℕ) (g : Fin (groupCount levels))
    (rows : height levels g ≤ n) (width : runStart levels g+groupSize levels g ≤ n)
    (positiveRows : 1 ≤ height levels g) (positiveSize : 1 ≤ groupSize levels g) :
    occupiedRBodyPrice levels g ≤
      800*n*(groupSize levels g*(2^groupLevel levels g))+(183+33*n)+22*(2^groupLevel levels g) := by
  have readClock := directory_read_upper_le levels g rows width
  have packed := resident_r_block_clock (height levels g) (groupSize levels g) (2^groupLevel levels g)
    positiveRows positiveSize (Nat.succ_le_of_lt (pow_pos (by decide) _))
  have larger := Nat.mul_le_mul_right (2^groupLevel levels g)
    (Nat.mul_le_mul_right (groupSize levels g) (Nat.mul_le_mul_left 800 rows))
  unfold occupiedRBodyPrice
  nlinarith

/-- The complete physical counted traversal, including both guard ticks per
group and the setup/final guard, is quadratic under the actual precision mass. -/
theorem occupied_r_total_price {n L : ℕ} (levels : Fin n → ℕ) (n2 : 2 ≤ n) (L1 : 1 ≤ L)
    (count : groupCount levels ≤ n) (rows : ∀ g, height levels g ≤ n)
    (width : ∀ g, runStart levels g+groupSize levels g ≤ n)
    (positiveRows : ∀ g, 1 ≤ height levels g) (positiveSize : ∀ g, 1 ≤ groupSize levels g)
    (mass : (∑ g,groupSize levels g*(2^groupLevel levels g)) ≤ 322*n*L) :
    (∑ g,occupiedRBodyPrice levels g)+2*groupCount levels+4 ≤ 300000*n^2*L := by
  let B := ∑ g,groupSize levels g*(2^groupLevel levels g)
  have bitSum : (∑ g,2^groupLevel levels g) ≤ B := by
    apply Finset.sum_le_sum
    intro g _
    exact Nat.le_mul_of_pos_left _ (positiveSize g)
  have billed : (∑ g,occupiedRBodyPrice levels g) ≤
      800*n*B+(183+33*n)*groupCount levels+22*B := by
    calc
      _ ≤ ∑ g,(800*n*(groupSize levels g*(2^groupLevel levels g))+(183+33*n)+22*(2^groupLevel levels g)) :=
        Finset.sum_le_sum (fun g _ => occupied_r_price_le levels g (rows g) (width g) (positiveRows g) (positiveSize g))
      _ = 800*n*B+(183+33*n)*groupCount levels+22*(∑ g,2^groupLevel levels g) := by
        dsimp [B]
        simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
          Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
        ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left 22 bitSum) _
  have cap : (∑ g,occupiedRBodyPrice levels g) ≤
      800*n*(322*n*L)+(183+33*n)*n+22*(322*n*L) := billed.trans
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ mass) (Nat.mul_le_mul_left _ count))
      (Nat.mul_le_mul_left _ mass))
  have nSquare : n ≤ n*n := by nlinarith
  have squareL : n*n ≤ n*n*L := Nat.le_mul_of_pos_right _ L1
  have nL : n*L ≤ n*n*L := Nat.mul_le_mul_right L nSquare
  have nBound : n ≤ n*n*L := nSquare.trans squareL
  have positive : 4 ≤ n*n*L := (show 4 ≤ n*n by nlinarith).trans squareL
  nlinarith

end NLARootBatch.TriangularPreparation
end

