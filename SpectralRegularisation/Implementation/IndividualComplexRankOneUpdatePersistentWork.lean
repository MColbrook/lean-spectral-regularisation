module

public import SpectralRegularisation.Implementation.IndividualComplexRankOneUpdateHeaderWork

@[expose] public section

/-! Persistent state for the actual complex update. Shared low and high
callee ABIs are allowed to vary internally and are explicitly restored
from the saved ordinary index words by the final program. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualComplexRankOneUpdateState
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLAIndividualComplexRankOneUpdateCode

def StableIndex (i : ℕ) : Prop :=
  (111000 ≤ i ∧ i ≤ 111040) ∨ (111500 ≤ i ∧ i ≤ 111723) ∨ i=111900 ∨ i=111901

def SharedIndex (i : ℕ) : Prop :=
  i=91094 ∨ i=91095 ∨ (106200 ≤ i ∧ i < 106300) ∨ (112200 ≤ i ∧ i < 112300)

structure Parameters (q R : ℕ) (initial current : MachineState) : Prop where
  indices : ∀ i,StableIndex i → current.indices i=(headerState q R initial).indices i

structure Persistent (q R : ℕ) (initial current : MachineState) : Prop where
  parameters : Parameters q R initial current
  high : ∀ i,90000 ≤ i → (i < 111000 ∨ 112000 ≤ i) → ¬SharedIndex i →
    current.indices i=initial.indices i
  memory : ∀ a,a < initial.indices 31 ∨ endPointer q R (initial.indices 0) (initial.indices 31) ≤ a →
    current.memory a=initial.memory a
  reals : ∀ r,10 ≤ r → current.registers r=initial.registers r

theorem stable_bounds (i : ℕ) (hi : StableIndex i) : 111000 ≤ i ∧ i ≤ 111901 := by
  unfold StableIndex at hi
  omega

theorem Parameters.transfer {q R : ℕ} {initial current final : MachineState}
    (h : Parameters q R initial current) (hf : ∀ i,StableIndex i → final.indices i=current.indices i) :
    Parameters q R initial final := ⟨fun i hi=>(hf i hi).trans (h.indices i hi)⟩

theorem Parameters.pc_transfer {q R : ℕ} {initial current : MachineState}
    (h : Parameters q R initial current) (pc : ℕ) : Parameters q R initial {current with pc:=pc} := ⟨h.indices⟩

theorem Persistent.transfer {q R : ℕ} {initial current final : MachineState}
    (h : Persistent q R initial current)
    (hP : ∀ i,StableIndex i → final.indices i=current.indices i)
    (hI : ∀ i,90000 ≤ i → (i < 111000 ∨ 112000 ≤ i) → ¬SharedIndex i → final.indices i=current.indices i)
    (hM : ∀ a,a < initial.indices 31 ∨ endPointer q R (initial.indices 0) (initial.indices 31) ≤ a →
      final.memory a=current.memory a)
    (hR : ∀ r,10 ≤ r → final.registers r=current.registers r) :
    Persistent q R initial final :=
  ⟨h.parameters.transfer hP,fun i hi ho hs=>(hI i hi ho hs).trans (h.high i hi ho hs),
    fun a ha=>(hM a ha).trans (h.memory a ha),fun r hr=>(hR r hr).trans (h.reals r hr)⟩

theorem Persistent.pc_transfer {q R : ℕ} {initial current : MachineState}
    (h : Persistent q R initial current) (pc : ℕ) : Persistent q R initial {current with pc:=pc} :=
  ⟨h.parameters.pc_transfer pc,h.high,h.memory,h.reals⟩

theorem Persistent.header (q R : ℕ) (initial : MachineState) :
    Persistent q R initial (headerState q R initial) := by
  refine ⟨⟨fun _ _=>rfl⟩,?_,?_,?_⟩
  · intro i hi ho hs
    exact header_index_frame q R initial i (ho.elim Or.inl (fun hh=>Or.inr (Or.inl hh)))
  · intro a ha
    exact congrFun (run_memory (headerAssignments q R) {initial with pc:=0}) a
  · intro r hr
    exact congrFun (run_reals (headerAssignments q R) {initial with pc:=0}) r

def SafeSetup (assignments : List Assignment) : Prop :=
  assignments.all (fun a=>decide ((destination a < 90000 ∨ (destination a=91094 ∨ destination a=91095 ∨
      (106200 ≤ destination a ∧ destination a < 106300) ∨
      (112200 ≤ destination a ∧ destination a < 112300))) ∧
    ¬((111000 ≤ destination a ∧ destination a ≤ 111040) ∨
      (111500 ≤ destination a ∧ destination a ≤ 111723) ∨
      destination a=111900 ∨ destination a=111901)))=true

theorem setup_outer_safe : SafeSetup outerSetup := by unfold SafeSetup;decide +kernel
theorem setup_fill_safe : SafeSetup fillSetup := by unfold SafeSetup;decide +kernel
theorem setup_product_safe : SafeSetup productSetup := by unfold SafeSetup;decide +kernel
theorem setup_difference_safe : SafeSetup differenceSetup := by unfold SafeSetup;decide +kernel
theorem setup_finish_safe : SafeSetup finishAssignments := by unfold SafeSetup;decide +kernel

theorem Persistent.run {q R : ℕ} {initial current : MachineState}
    (h : Persistent q R initial current) (assignments : List Assignment) (hs : SafeSetup assignments) :
    Persistent q R initial (run assignments current) := by
  apply h.transfer
  · intro i hi
    apply run_index_outside
    intro a ha he
    have hh:=of_decide_eq_true ((List.all_eq_true.mp hs) a ha)
    exact hh.2 (he ▸ hi)
  · intro i hi ho hn
    apply run_index_outside
    intro a ha he
    have hh:=of_decide_eq_true ((List.all_eq_true.mp hs) a ha)
    rw [←he] at hh
    exact hh.1.elim (fun hLow=>not_lt_of_ge hi hLow) hn
  · intro a ha
    exact congrFun (run_memory assignments current) a
  · intro r hr
    exact congrFun (run_reals assignments current) r

theorem Parameters.input {q R : ℕ} {initial current : MachineState}
    (h : Parameters q R initial current) (slot : ℕ) (hs : slot∈[111001,111002,111003,111004]) :
    current.indices slot=initial.indices slot := by
  have hb : StableIndex slot := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    unfold StableIndex
    omega
  exact (h.indices slot hb).trans (header_index_frame q R initial slot (Or.inr (Or.inr hs)))

theorem Parameters.dimensions {q R : ℕ} {initial current : MachineState}
    (h : Parameters q R initial current) :
    current.indices 111000=initial.indices 0 ∧ current.indices 111005=initial.indices 31 ∧
      current.indices 111006=initial.indices 0*initial.indices 0 ∧
      current.indices 111007=2*(initial.indices 0*initial.indices 0) ∧
      current.indices 111020=NLARootOldPoleOuterLayout.paddingCost q R := by
  obtain ⟨hn,hB,hN,hW,hp⟩:=header_dimensions q R initial
  exact ⟨(h.indices 111000 (by simp [StableIndex])).trans hn,
    (h.indices 111005 (by simp [StableIndex])).trans hB,
    (h.indices 111006 (by simp [StableIndex])).trans hN,
    (h.indices 111007 (by simp [StableIndex])).trans hW,
    (h.indices 111020 (by simp [StableIndex])).trans hp⟩

theorem Parameters.constants {q R : ℕ} {initial current : MachineState}
    (h : Parameters q R initial current) : current.indices 111900=0 ∧ current.indices 111901=1 := by
  obtain ⟨hz,ho⟩:=header_constants q R initial
  exact ⟨(h.indices 111900 (by simp [StableIndex])).trans hz,
    (h.indices 111901 (by simp [StableIndex])).trans ho⟩

theorem Parameters.pointers {q R : ℕ} {initial current : MachineState}
    (h : Parameters q R initial current) :
    current.indices 111010=initial.indices 31 ∧
      current.indices 111011=NLARootOldPoleOuterLayout.endPointer q R (initial.indices 0) (initial.indices 31) ∧
      current.indices 111012=NLARootOldPoleOuterLayout.endPointer q R (initial.indices 0) (initial.indices 31)+2*(initial.indices 0*initial.indices 0) ∧
      current.indices 111013=NLARootOldPoleOuterLayout.endPointer q R (initial.indices 0) (initial.indices 31)+4*(initial.indices 0*initial.indices 0) ∧
      current.indices 111016=endPointer q R (initial.indices 0) (initial.indices 31) ∧
      current.indices 111040=initial.indices 111004+1 := by
  obtain ⟨hP,hFill,hScaled,hUpdated,hEnd,hNext⟩:=header_pointers q R initial
  exact ⟨(h.indices 111010 (by simp [StableIndex])).trans hP,
    (h.indices 111011 (by simp [StableIndex])).trans hFill,
    (h.indices 111012 (by simp [StableIndex])).trans hScaled,
    (h.indices 111013 (by simp [StableIndex])).trans hUpdated,
    (h.indices 111016 (by simp [StableIndex])).trans hEnd,
    (h.indices 111040 (by simp [StableIndex])).trans hNext⟩

theorem Parameters.cache {q R : ℕ} {initial current : MachineState}
    (h : Parameters q R initial current) (entry : ℕ×ℕ) (hm : entry∈savedIndices.zipIdx) :
    current.indices (111500+entry.2)=initial.indices entry.1 :=
  (h.indices _ (Or.inr (Or.inl (cache_range entry hm)))).trans (header_cache q R initial entry hm)

end NLAIndividualComplexRankOneUpdateState
end
