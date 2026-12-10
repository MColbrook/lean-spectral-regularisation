module

/- Exact exit specification and memory-frame composition for the annulus scan. -/
public import SpectralRegularisation.Implementation.AnnulusScanRepresentationWork

@[expose] public section

noncomputable section
namespace NLAAnnulusScanCompletion
open DeterministicSpectralRegularisation NLAAnnulusScanMachine NLAAnnulusScanLogic
  NLAAnnulusScanRepresentation NLAAnnulusInterval

structure CompleteRep (m left right k j : ℕ) (eta : ℝ) (L U : Fin m → ℝ)
    (initial final : MachineState) : Prop where
  pc : final.pc=21
  count : final.indices 0=m
  leftBase : final.indices 15=left
  rightBase : final.indices 16=right
  cursor : final.indices 1=k
  annulus : final.indices 4=j
  innerRadius : final.registers 0=inner m j eta
  outerRadius : final.registers 1=outer m j eta
  countBound : k ≤ m
  annulusBound : j ≤ k
  before : ∀ t : Fin m, t.val < k → U t < inner m j eta
  after : ∀ t : Fin m, k ≤ t.val → outer m j eta < L t
  memory : final.memory=initial.memory
  indices : ∀ r, 19 ≤ r → final.indices r=initial.indices r
  registers : ∀ r, 7 ≤ r → final.registers r=initial.registers r

theorem exit_complete (m left right i j : ℕ) (eta : ℝ) (L U : Fin m → ℝ)
    (s : MachineState) (h : LoopRep m left right i j eta s) (hi : i<m) (hj : j ≤ i)
    (hBefore : ∀ t : Fin m, t.val < i → U t < inner m j eta)
    (hMono : Monotone L) (hL : outer m j eta < L ⟨i,hi⟩) :
    CompleteRep m left right i j eta L U s (exitState s) := by
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,by omega,hj,hBefore,
    after_of_monotone L hi hMono hL,rfl,?_,?_⟩
  · simpa [exitState,loadedPair,loadedUpper] using h.count
  · simpa [exitState,loadedPair,loadedUpper] using h.leftBase
  · simpa [exitState,loadedPair,loadedUpper] using h.rightBase
  · simpa [exitState,loadedPair,loadedUpper] using h.cursor
  · simpa [exitState,loadedPair,loadedUpper] using h.annulus
  · simpa [exitState,loadedPair,loadedUpper] using h.innerRadius
  · simpa [exitState,loadedPair,loadedUpper] using h.outerRadius
  · exact fun r hr => ((state_frames s).1 r hr).2.2.2.1
  · exact fun r hr => ((state_frames s).2 r hr).2.2.2.1

theorem exhausted_complete (m left right j : ℕ) (eta : ℝ) (L U : Fin m → ℝ)
    (s : MachineState) (h : LoopRep m left right m j eta s) (hj : j ≤ m)
    (hBefore : ∀ t : Fin m, t.val < m → U t < inner m j eta) :
    CompleteRep m left right m j eta L U s (exhaustedState s) := by
  exact ⟨rfl,h.count,h.leftBase,h.rightBase,h.cursor,h.annulus,h.innerRadius,h.outerRadius,
    le_rfl,hj,hBefore,fun t ht => False.elim (by omega),rfl,fun r _ => rfl,fun r _ => rfl⟩

theorem complete_frame_trans (m left right k j : ℕ) (eta : ℝ) (L U : Fin m → ℝ)
    (initial middle final : MachineState) (h : CompleteRep m left right k j eta L U middle final)
    (hm : middle.memory=initial.memory)
    (hi : ∀ r, 19 ≤ r → middle.indices r=initial.indices r)
    (hr : ∀ r, 7 ≤ r → middle.registers r=initial.registers r) :
    CompleteRep m left right k j eta L U initial final := by
  exact {h with
    memory := h.memory.trans hm
    indices := fun r ht => (h.indices r ht).trans (hi r ht)
    registers := fun r ht => (h.registers r ht).trans (hr r ht)}

end NLAAnnulusScanCompletion
end
