module

public import SpectralRegularisation.Implementation.FastL1RawProgramWork
public import SpectralRegularisation.Implementation.FastL1PhaseDataWork

@[expose] public section

/-! The raw controller's computed layout and saved low Nat registers.
Every field below is produced by its literal header and retained by
checked callee frames; none becomes an additional raw-input premise. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1RawData
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastL1RawProgram

def CacheKey (r : ℕ) : Prop:=r=31 ∨ r=114001 ∨ r=114300 ∨ r=114379 ∨ 114850 ≤ r
def ExternalIndex (r : ℕ) : Prop:=5 ≤ r ∧ r≠31 ∧ (r<114300 ∨ 115000 ≤ r)

structure Cached (n source output : ℕ) (original s : MachineState) : Prop where
  count : s.indices 114379=n
  source_ptr : s.indices 114001=source
  output_base : s.indices 114300=output
  front : s.indices 31=output
  old_front : s.indices 114850=output
  first : s.indices 114851=output+n
  second : s.indices 114852=output+4*n
  tree : s.indices 114853=output+7*n
  zero : s.indices 114914=0
  one : s.indices 114915=1
  scale : s.indices 114920=128
  low_cache : ∀ r,r<5 → s.indices (114900+r)=original.indices r

structure Frame (n output : ℕ) (s t : MachineState) : Prop where
  memory : ∀ x,x<output ∨ output+128*n ≤ x → t.memory x=s.memory x
  indices : ∀ r,ExternalIndex r → t.indices r=s.indices r
  registers : ∀ r,24 ≤ r → t.registers r=s.registers r

theorem cached_pc {n source output : ℕ} {original s : MachineState}
    (h : Cached n source output original s) (pc : ℕ) : Cached n source output original {s with pc:=pc}:={h with}

theorem cached_frame {n source output : ℕ} {original s t : MachineState}
    (h : Cached n source output original s) (hI : ∀ r,CacheKey r → t.indices r=s.indices r) :
    Cached n source output original t := by
  refine {
    count:=(hI 114379 (by unfold CacheKey;decide)).trans h.count
    source_ptr:=(hI 114001 (by unfold CacheKey;decide)).trans h.source_ptr
    output_base:=(hI 114300 (by unfold CacheKey;decide)).trans h.output_base
    front:=(hI 31 (by unfold CacheKey;decide)).trans h.front
    old_front:=(hI 114850 (by unfold CacheKey;decide)).trans h.old_front
    first:=(hI 114851 (by unfold CacheKey;decide)).trans h.first
    second:=(hI 114852 (by unfold CacheKey;decide)).trans h.second
    tree:=(hI 114853 (by unfold CacheKey;decide)).trans h.tree
    zero:=(hI 114914 (by unfold CacheKey;decide)).trans h.zero
    one:=(hI 114915 (by unfold CacheKey;decide)).trans h.one
    scale:=(hI 114920 (by unfold CacheKey;decide)).trans h.scale
    low_cache:=?_}
  intro r hr
  exact (hI (114900+r) (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))).trans (h.low_cache r hr)

theorem cached_layout {n source output D : ℕ} {original s : MachineState}
    (h : Cached n source output original s) (hPower : s.indices 114381=2^D) (hDepth : s.indices 114382=D) :
    NLAFastL1PhaseData.Params n source output D s :=
  ⟨h.count,h.source_ptr,h.output_base,h.first,h.second,h.tree,hPower,hDepth,h.zero,h.one⟩

theorem phase_keeps_cache (r : ℕ) (h : CacheKey r) : NLAFastL1PhaseData.KeptIndex r:=by
  unfold CacheKey at h
  unfold NLAFastL1PhaseData.KeptIndex
  omega
theorem phase_keeps_external (r : ℕ) (h : ExternalIndex r) : NLAFastL1PhaseData.KeptIndex r:=by
  unfold ExternalIndex at h
  unfold NLAFastL1PhaseData.KeptIndex
  omega

theorem frame_pc {n output : ℕ} {s t : MachineState} (h : Frame n output s t) (pc : ℕ) :
    Frame n output s {t with pc:=pc}:={h with}
theorem frame_trans {n output : ℕ} {s t u : MachineState} (h : Frame n output s t) (g : Frame n output t u) :
    Frame n output s u:=⟨fun x hx=>(g.memory x hx).trans (h.memory x hx),
      fun r hr=>(g.indices r hr).trans (h.indices r hr),fun r hr=>(g.registers r hr).trans (h.registers r hr)⟩
theorem frame_source {n source output : ℕ} {s t : MachineState} (h : Frame n output s t)
    (hSpan : source+2*n ≤ output) : ∀ r,r<2*n → t.memory (source+r)=s.memory (source+r):=by
  intro r hr
  exact h.memory (source+r) (Or.inl (by omega))

theorem setup_cached (s : MachineState) :
    Cached (s.indices 0) (s.indices 114001) (s.indices 31) s (run setupAssignments s) := by
  constructor
  all_goals first
    | (intro r hr;interval_cases r <;> simp [setupAssignments,run,applyAssignment,destination,value,Nat.mul_comm])
    | simp [setupAssignments,run,applyAssignment,destination,value,Nat.mul_comm]

theorem setup_input (s : MachineState) : (run setupAssignments s).indices 114380=s.indices 0:=by
  simp [setupAssignments,run,applyAssignment,destination,value,Nat.mul_comm]

theorem setup_index_frame (s : MachineState) (r : ℕ) (hr : r<114300 ∨ 115000 ≤ r) :
    (run setupAssignments s).indices r=s.indices r := by
  apply run_index_outside
  intro a ha
  simp [setupAssignments] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp [destination];omega

theorem setup_frame (s : MachineState) : Frame (s.indices 0) (s.indices 31) s (run setupAssignments s):=by
  refine ⟨fun x _=>congrFun (run_memory setupAssignments s) x,?_,fun r _=>congrFun (run_reals setupAssignments s) r⟩
  intro r hr
  exact setup_index_frame s r hr.2.2

theorem return_values (n source output : ℕ) (original s : MachineState)
    (h : Cached n source output original s) :
    (run returnAssignments s).indices 31=output+128*n ∧
      (run returnAssignments s).indices 114300=output ∧
      (∀ r,r<5 → (run returnAssignments s).indices r=original.indices r) := by
  refine ⟨?_,?_,?_⟩
  · simp [returnAssignments,run,applyAssignment,destination,value,h.old_front,h.count,h.scale,h.zero,Nat.mul_comm]
  · simpa [returnAssignments,run,applyAssignment,destination,value] using h.output_base
  · intro r hr
    interval_cases r <;>
      simp [returnAssignments,run,applyAssignment,destination,value,h.zero,h.low_cache 0 (by decide),
        h.low_cache 1 (by decide),h.low_cache 2 (by decide),h.low_cache 3 (by decide),h.low_cache 4 (by decide)]

theorem return_index_frame (s : MachineState) (r : ℕ) (hr : ExternalIndex r) :
    (run returnAssignments s).indices r=s.indices r := by
  apply run_index_outside
  intro a ha
  simp [returnAssignments] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals unfold ExternalIndex at hr;simp [destination];omega

end NLAFastL1RawData
end
