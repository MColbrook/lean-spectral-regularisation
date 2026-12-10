module

public import SpectralRegularisation.Implementation.RootBatchOccupiedRBodyWork
public import SpectralRegularisation.Implementation.RootBatchReferencePreparedOccupiedRArenaWork
public import SpectralRegularisation.Implementation.RootBatchOccupiedRInputsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
namespace NLARootBatch.TriangularPreparation
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootBatch.Packed NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups

theorem construct_occupied_r_with_arena {n : ℕ} (levels : Fin n → ℕ) (g : Fin (groupCount levels))
    (left : Bool) (R : ℕ → ℕ → ℂ) (a : MachineState) (pc : a.pc = 0)
    (input : OccupiedRInputs levels g left R a) :
    ∃ t f cols bias, execute (constructOccupiedR left) t a = some f ∧ Halted (constructOccupiedR left) f ∧
      t ≤ occupiedRBodyPrice levels g ∧
      StoredRDescriptor (a.indices 183049) (f.indices 31)
        (a.indices (descriptorArenaPort left)+21*g.val) n (2^groupLevel levels g)
        (height levels g) (groupSize levels g) cols bias
        (fun p i j => complexPlane p (R i (runStart levels g+j)/4)) f.memory ∧
      f.indices 31≤a.indices 31+10*(n+1)^2 ∧ a.indices 31 ≤ f.indices 31 ∧
      (∀ x, x<a.indices 31 → (x<a.indices (descriptorArenaPort left)+21*g.val ∨
        a.indices (descriptorArenaPort left)+21*g.val+21≤x) → f.memory x=a.memory x) ∧
      (∀ k, 178214 ≤ k → k ∉ [181221,181222,181223,181224,183010,183042,183043,183044,183045] →
        f.indices k=a.indices k) ∧
      (∀ k, 178207 ≤ k → f.registers k=a.registers k) := by
  obtain ⟨u,h,prep,prepHalt,clock,resident,old,high,reals,area,grow,fresh⟩ :=
    prepare_occupied_r_fresh_with_arena levels g left a pc input.positive input.current input.dimension input.row
      input.rows input.width input.live input.budget R input.input input.bound
  let h0 := {h with pc := 0}
  obtain ⟨selectRun,selectHalt,pointer,selectMemory,selectReals,selectIx⟩ := select_descriptor_record left h0 rfl
  let s := {run (selectDescriptorRecord left) h0 with pc := 0}
  have low (k : ℕ) (small : k<133005) : s.indices k=h.indices k := by
    apply selectIx
    intro member
    obtain ⟨q,hm,eq⟩ := List.mem_map.mp member
    have large : 133005 ≤ destination q := by
      have all : ∀ q∈selectDescriptorRecord left, 133005 ≤ destination q := by cases left <;> decide +kernel
      exact all q hm
    omega
  have sMemory : s.memory=h.memory := selectMemory
  have sReals : s.registers=h.registers := selectReals
  have selected : ResidentR s n (2^groupLevel levels g) (height levels g) (groupSize levels g)
      (fun p i j => complexPlane p (R i (runStart levels g+j)/4)) :=
    resident_r_low_frame resident low sReals sMemory
  have target : s.indices 133005=a.indices (descriptorArenaPort left)+21*g.val := by
    change (run (selectDescriptorRecord left) h0).indices 133005 = _
    rw [pointer]
    change h.indices (descriptorArenaPort left)+21*h.indices 181220 = _
    rw [high _ (by cases left <;> decide) (by cases left <;> decide),high _ (by decide) (by decide),input.current]
  have record : s.indices 133005+21 ≤ a.indices 183049 := by
    rw [target]
    have bound := input.recordLow
    omega
  have lower (p : Bool) : a.indices 183049 ≤ s.indices (nextColumn p) ∧
      a.indices 183049 ≤ s.indices (nextBias p) := by
    rw [low _ (by cases p <;> decide),low _ (by cases p <;> decide)]
    exact ⟨input.floorLive.trans (fresh p).1,input.floorLive.trans (fresh p).2⟩
  obtain ⟨f,write,writeHalt,stored,keep,ix,regs,front⟩ :=
    store_resident_r_descriptor s rfl selected record lower
  have middle := execute_sequence _ _ _ _ _ _ _ selectRun selectHalt write
  have total := execute_sequence _ _ _ _ _ _ _ prep prepHalt middle
  refine ⟨_,_,(fun p => s.indices (nextColumn p)),(fun p => s.indices (nextBias p)),total,halted_sequence _ _ _ (halted_sequence _ _ _ writeHalt),?_,?_,?_,?_,?_,?_,?_⟩
  · change u+1+(4+1+63) ≤ _
    unfold occupiedRBodyPrice residentRUpper
    omega
  · change StoredRDescriptor _ (f.indices 31) _ _ _ _ _ _ _ _ f.memory
    simpa only [target] using stored
  · change f.indices 31≤_;rw [front,low 31 (by decide)];exact area
  · change a.indices 31 ≤ f.indices 31
    rw [front,low 31 (by decide)]
    exact grow
  · intro x hx outside
    apply (keep x ?_).trans ((congrFun sMemory x).trans (old x hx))
    intro o member
    have small : o<21 := by
      have all : ∀ o∈rNaturalFields.map Prod.fst++rRealFields.map Prod.fst, o<21 := by decide +kernel
      exact all o member
    rw [target]
    omega
  · intro k large outside
    apply (ix k (by omega)).trans ((selectIx k ?_).trans (high k large ?_))
    · simp only [selectDescriptorRecord,List.map_cons,List.map_nil,destination,List.mem_cons,List.not_mem_nil,
        or_false,not_or]
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at outside
      omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at outside ⊢
      tauto
  · intro k large
    exact (regs k (by omega)).trans ((congrFun sReals k).trans (reals k large))

end NLARootBatch.TriangularPreparation
end

