module

public import SpectralRegularisation.Implementation.VectorSquaredSumDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorComponentMax
open NLAVectorSquaredSumProgram NLAVectorSquaredSumData
open scoped BigOperators

def select (old value : ℝ) : ℝ := if old^2 < value^2 then value else old

def maximum (count stride source : ℕ) (memory : ℕ→ℝ) : ℝ :=
  match count with
  | 0 => 0
  | k+1 => select (select (maximum k stride source memory)
      (memory (source+2*stride*k))) (memory (source+2*stride*k+1))

theorem select_square (a b : ℝ) : (select a b)^2=max (a^2) (b^2) := by
  unfold select
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · exact (max_eq_left (le_of_not_gt h)).symm

theorem maximum_zero (stride source : ℕ) (memory : ℕ→ℝ) :
    maximum 0 stride source memory=0 := rfl

theorem maximum_square_step (k stride source : ℕ) (memory : ℕ→ℝ) :
    (maximum (k+1) stride source memory)^2=
      max (max ((maximum k stride source memory)^2) (memory (source+2*stride*k)^2))
        (memory (source+2*stride*k+1)^2) := by
  simp only [maximum,select_square]

theorem maximum_square_le_value (count stride source : ℕ) (memory : ℕ→ℝ) :
    (maximum count stride source memory)^2 ≤ value count stride source memory := by
  induction count with
  | zero => simp [maximum,value]
  | succ k ih =>
    rw [maximum_square_step,value_succ]
    apply max_le
    · apply max_le
      · nlinarith [sq_nonneg (memory (source+2*stride*k)),sq_nonneg (memory (source+2*stride*k+1))]
      · nlinarith [value_nonnegative k stride source memory,sq_nonneg (memory (source+2*stride*k+1))]
    · nlinarith [value_nonnegative k stride source memory,sq_nonneg (memory (source+2*stride*k))]

theorem component_squares_le_maximum (count stride source : ℕ) (memory : ℕ→ℝ) :
    ∀j,j<count → memory (source+2*stride*j)^2 ≤ (maximum count stride source memory)^2 ∧
      memory (source+2*stride*j+1)^2 ≤ (maximum count stride source memory)^2 := by
  induction count with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    rw [maximum_square_step]
    by_cases hk : j<k
    · have h:=ih j hk
      exact ⟨h.1.trans ((le_max_left _ _).trans (le_max_left _ _)),
        h.2.trans ((le_max_left _ _).trans (le_max_left _ _))⟩
    · have hjk : j=k := by omega
      subst j
      exact ⟨(le_max_right _ _).trans (le_max_left _ _),le_max_right _ _⟩

theorem value_le_dimension_maximum (count stride source : ℕ) (memory : ℕ→ℝ) :
    value count stride source memory ≤ (2*(count:ℝ))*(maximum count stride source memory)^2 := by
  unfold value
  calc
    _ ≤ (Finset.range count).sum (fun _=>2*(maximum count stride source memory)^2) := by
      apply Finset.sum_le_sum
      intro j hj
      have h:=component_squares_le_maximum count stride source memory j (Finset.mem_range.mp hj)
      linarith
    _ = (2*(count:ℝ))*(maximum count stride source memory)^2 := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      ring

theorem positive_maximum (count stride source : ℕ) (memory : ℕ→ℝ)
    (h : 0 < value count stride source memory) :
    0 < |maximum count stride source memory| := by
  have hb:=value_le_dimension_maximum count stride source memory
  apply abs_pos.mpr
  intro he
  rw [he] at hb
  nlinarith

theorem scaled_value (count stride source : ℕ) (memory : ℕ→ℝ) (c : ℝ) (hc : c≠0) :
    value count stride source (fun i=>memory i/c)=value count stride source memory/c^2 := by
  unfold value
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  field_simp
  <;> ring

theorem dimension_calibration (count stride source : ℕ) (memory : ℕ→ℝ)
    (h : 0 < value count stride source memory) :
    1 ≤ value count stride source (fun i=>memory i/|maximum count stride source memory|) ∧
      value count stride source (fun i=>memory i/|maximum count stride source memory|) ≤ 2*(count:ℝ) := by
  have hc:=positive_maximum count stride source memory h
  have hs : 0 < |maximum count stride source memory|^2 := sq_pos_of_pos hc
  rw [scaled_value count stride source memory _ (ne_of_gt hc)]
  constructor
  · apply (le_div_iff₀ hs).2
    simpa only [one_mul,sq_abs] using maximum_square_le_value count stride source memory
  · apply (div_le_iff₀ hs).2
    simpa only [sq_abs] using value_le_dimension_maximum count stride source memory

end NLAVectorComponentMax
