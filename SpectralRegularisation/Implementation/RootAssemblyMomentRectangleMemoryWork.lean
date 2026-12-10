module

public import SpectralRegularisation.Implementation.RootAssemblyMomentRectangleScanWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation

def planeAddress (dst area idx:ℕ)(imag:Bool):ℕ:=dst+(if imag then area else 0)+idx

structure RectangleMemory (dst rows cols filled:ℕ) (initial:ℕ→ℝ) (V:Bool→ℕ→ℕ→ℝ) (s:MachineState):Prop where
  old : ∀ x,x<dst → s.memory x=initial x
  past : ∀ (i:ℕ),i<rows → ∀(j:ℕ),j<cols → i*cols+j<filled →
    ∀ part,s.memory (planeAddress dst (rows*cols) (i*cols+j) part)=V part i j

theorem row_cell_range {i j rows cols:ℕ} (ri:i<rows) (cj:j<cols):i*cols+j<rows*cols:=by
  have h:=Nat.mul_le_mul_right cols (Nat.succ_le_of_lt ri);rw [Nat.succ_mul] at h;omega

theorem rectangle_memory_start (dst rows cols:ℕ) (s:MachineState)(V:Bool→ℕ→ℕ→ℝ):
    RectangleMemory dst rows cols 0 s.memory V s:=by
  exact ⟨fun _ _=>rfl,fun _ _ _ _ h=>by omega⟩

theorem RectangleMemory.new_cell {dst rows cols i j:ℕ}{initial:ℕ→ℝ}{V:Bool→ℕ→ℕ→ℝ}{s f:MachineState}
   (h:RectangleMemory dst rows cols (i*cols+j) initial V s)(hi:i<rows)(hj:j<cols)
   (write:∀part,f.memory (planeAddress dst (rows*cols) (i*cols+j) part)=V part i j)
   (keep:∀x,x≠planeAddress dst (rows*cols) (i*cols+j) false →
     x≠planeAddress dst (rows*cols) (i*cols+j) true → f.memory x=s.memory x):
    RectangleMemory dst rows cols (i*cols+j+1) initial V f:=by
  have cur:=row_cell_range hi hj
  constructor
  · intro x hx;exact (keep x (by simp [planeAddress];omega) (by simp [planeAddress];omega)).trans (h.old x hx)
  · intro i' hi' j' hj' prior part
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ prior) with less|same
    · have bound:=row_cell_range hi' hj'
      rw [keep _ (by cases part <;>simp [planeAddress] <;>omega) (by cases part <;>simp [planeAddress] <;>omega)]
      exact h.past _ hi' _ hj' less part
    · have sameRow:i'=i:=by
        by_contra ne;rcases Nat.lt_or_gt_of_ne ne with lt|gt
        · have ord:=Nat.mul_le_mul_right cols (Nat.succ_le_of_lt lt);rw [Nat.succ_mul] at ord;omega
        · have ord:=Nat.mul_le_mul_right cols (Nat.succ_le_of_lt gt);rw [Nat.succ_mul] at ord;omega
      subst i';have sameCol:j'=j:=by omega
      subst j';exact write part

theorem RectangleMemory.copy {dst rows cols k:ℕ}{initial:ℕ→ℝ}{V:Bool→ℕ→ℕ→ℝ}{s f:MachineState}
    (h:RectangleMemory dst rows cols k initial V s)(mem:f.memory=s.memory):
    RectangleMemory dst rows cols k initial V f:=by
  exact ⟨fun x hx=>(congrFun mem x).trans (h.old x hx),fun i hi j hj prev part=>
    (congrFun mem _).trans (h.past i hi j hj prev part)⟩
end NLARootBatch.MomentConstruction
end
