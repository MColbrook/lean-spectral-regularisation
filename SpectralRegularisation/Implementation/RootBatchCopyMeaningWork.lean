module

public import SpectralRegularisation.Implementation.RootBatchBlockCopiesWork

@[expose] public section

/-! Word-level meaning of a sequence of block copies. The source of a
later field may lie on either side of the reserved target record. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Copy
open DeterministicSpectralRegularisation

def outside (x left size : ℕ) : Prop := x<left ∨ left+size≤x

theorem images_outside (a : MachineState) (ps : List Ports) (mem : ℕ→ℝ) (x : ℕ)
    (h : ∀ p∈ps,outside x (a.indices p.dst) (a.indices p.len)) :
    images a ps mem x=mem x := by
  induction ps generalizing mem with
  | nil=>rfl
  | cons p ps ih=>
    have later:=ih (placed a p mem) (fun q hq=>h q (by simp [hq]))
    exact later.trans (memoryBlockWrite_outside _ _ _ _ _ (h p (by simp)))

theorem images_app (a : MachineState) (xs ys : List Ports) (mem : ℕ→ℝ) :
    images a (xs++ys) mem=images a ys (images a xs mem) := by
  induction xs generalizing mem with
  | nil=>rfl
  | cons p xs ih=>exact ih (placed a p mem)

theorem images_field (a : MachineState) (before after : List Ports) (p : Ports) (mem : ℕ→ℝ)
    (j : ℕ) (hj : j<a.indices p.len)
    (safeSrc : ∀ q∈before,outside (a.indices p.src+j) (a.indices q.dst) (a.indices q.len))
    (safeDst : ∀ q∈after,outside (a.indices p.dst+j) (a.indices q.dst) (a.indices q.len)) :
    images a (before++p::after) mem (a.indices p.dst+j)=mem (a.indices p.src+j) := by
  rw [images_app]
  change images a after (placed a p (images a before mem)) (a.indices p.dst+j)=_
  rw [images_outside _ _ _ _ safeDst,placed,memoryBlockWrite_inside _ _ _ _ _ hj,images_outside _ _ _ _ safeSrc]

end NLARootBatch.Copy
end
