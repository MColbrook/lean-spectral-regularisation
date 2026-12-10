module

public import SpectralRegularisation.Implementation.FastL1PhaseProgramWork

@[expose] public section

/-! Ordinary phase metadata, exact canonical generated lists and caller
frames. The tree shape and scenes are consequences of physical code. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1PhaseData
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastL1Record
  NLAFastL1RecordGenerateMath NLAFastL1GeneratedPointMath NLAFastL1PhaseProgram

def KeptIndex (r : ℕ) : Prop:=5 ≤ r ∧
  (r<114310 ∨ r=114379 ∨ r=114381 ∨ r=114382 ∨ 114850 ≤ r)

structure Params (n source output D : ℕ) (s : MachineState) : Prop where
  count : s.indices 114379=n
  source_ptr : s.indices 114001=source
  output_base : s.indices 114300=output
  first : s.indices 114851=output+n
  second : s.indices 114852=output+4*n
  tree : s.indices 114853=output+7*n
  power : s.indices 114381=2^D
  depth : s.indices 114382=D
  zero : s.indices 114914=0
  one : s.indices 114915=1

structure ScratchFrame (n output : ℕ) (s t : MachineState) : Prop where
  memory : ∀ a,a<output+n ∨ output+128*n ≤ a → t.memory a=s.memory a
  indices : ∀ r,KeptIndex r → t.indices r=s.indices r
  registers : ∀ r,24 ≤ r → t.registers r=s.registers r

def rows (mode : Bool) (n source : ℕ) (memory : ℕ → ℝ) (sx sy : ℝ) : List Record:=
  (List.range n).map (makeRecord mode memory source sx sy)
def sortedRows (mode : Bool) (n source : ℕ) (memory : ℕ → ℝ) (sx sy : ℝ) : List Record:=
  (rows mode n source memory sx sy).mergeSort (fun u v=>decide (u ≤ v))

theorem rows_length (mode : Bool) (n source : ℕ) (memory : ℕ → ℝ) (sx sy : ℝ) :
    (rows mode n source memory sx sy).length=n:=by simp [rows]
theorem sortedRows_length (mode : Bool) (n source : ℕ) (memory : ℕ → ℝ) (sx sy : ℝ) :
    (sortedRows mode n source memory sx sy).length=n:=by simp [sortedRows,rows]

theorem rows_congr (mode : Bool) (n source : ℕ) (old new : ℕ → ℝ) (sx sy : ℝ)
    (hWords : ∀ a,a<2*n → new (source+a)=old (source+a)) :
    rows mode n source new sx sy=rows mode n source old sx sy:=by
  apply List.map_congr_left
  intro j hj
  have hjn : j<n:=List.mem_range.mp hj
  exact makeRecord_congr mode old new source sx sy j (hWords (2*j) (by omega))
    (by simpa only [Nat.add_assoc] using hWords (2*j+1) (by omega))

theorem params_pc {n source output D : ℕ} {s : MachineState} (h : Params n source output D s) (pc : ℕ) :
    Params n source output D {s with pc:=pc}:={h with}

theorem params_frame {n source output D : ℕ} {s t : MachineState}
    (h : Params n source output D s) (hI : ∀ r,KeptIndex r → t.indices r=s.indices r) :
    Params n source output D t := by
  refine {
    count:=(hI 114379 (by unfold KeptIndex;decide)).trans h.count
    source_ptr:=(hI 114001 (by unfold KeptIndex;decide)).trans h.source_ptr
    output_base:=(hI 114300 (by unfold KeptIndex;decide)).trans h.output_base
    first:=(hI 114851 (by unfold KeptIndex;decide)).trans h.first
    second:=(hI 114852 (by unfold KeptIndex;decide)).trans h.second
    tree:=(hI 114853 (by unfold KeptIndex;decide)).trans h.tree
    power:=(hI 114381 (by unfold KeptIndex;decide)).trans h.power
    depth:=(hI 114382 (by unfold KeptIndex;decide)).trans h.depth
    zero:=(hI 114914 (by unfold KeptIndex;decide)).trans h.zero
    one:=(hI 114915 (by unfold KeptIndex;decide)).trans h.one}

theorem scratch_refl (n output : ℕ) (s : MachineState) : ScratchFrame n output s s:=
  ⟨fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl⟩
theorem scratch_trans {n output : ℕ} {s t u : MachineState}
    (h : ScratchFrame n output s t) (g : ScratchFrame n output t u) : ScratchFrame n output s u:=
  ⟨fun a ha=>(g.memory a ha).trans (h.memory a ha),
   fun r hr=>(g.indices r hr).trans (h.indices r hr),
   fun r hr=>(g.registers r hr).trans (h.registers r hr)⟩
theorem scratch_pc {n output : ℕ} {s t : MachineState} (h : ScratchFrame n output s t) (pc : ℕ) :
    ScratchFrame n output s {t with pc:=pc}:={h with}

theorem scratch_source {n source output : ℕ} {s t : MachineState}
    (h : ScratchFrame n output s t) (hSpan : source+2*n ≤ output) :
    ∀ a,a<2*n → t.memory (source+a)=s.memory (source+a):=by
  intro a ha
  exact h.memory (source+a) (Or.inl (by omega))
theorem scratch_output {n output : ℕ} {s t : MachineState}
    (h : ScratchFrame n output s t) (q : ℕ) (hq : q<n) : t.memory (output+q)=s.memory (output+q):=
  h.memory (output+q) (Or.inl (by omega))

theorem args_frame (assignments : List Assignment)
    (hArgs : assignments=genArgs ∨ assignments=sortArgs ∨ assignments=ctorArgs ∨ assignments=sweepArgs)
    (n output : ℕ) (s : MachineState) : ScratchFrame n output s (run assignments s) := by
  refine ⟨fun a _=>congrFun (run_memory assignments s) a,?_,fun r _=>congrFun (run_reals assignments s) r⟩
  intro r hr
  apply run_index_outside
  intro a ha
  unfold KeptIndex at hr
  rcases hArgs with rfl|rfl|rfl|rfl
  all_goals simp [genArgs,sortArgs,ctorArgs,sweepArgs] at ha
  all_goals rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [destination] <;> omega

theorem gen_args_values (n source output D : ℕ) (s : MachineState) (h : Params n source output D s) :
    (run genArgs s).indices 114800=n ∧ (run genArgs s).indices 114801=source ∧
      (run genArgs s).indices 114802=output+n := by
  simp [genArgs,run,applyAssignment,destination,value,h.count,h.source_ptr,h.first,h.zero]
theorem sort_args_values (n source output D : ℕ) (s : MachineState) (h : Params n source output D s) :
    (run sortArgs s).indices 114310=n ∧ (run sortArgs s).indices 114311=output+n ∧
      (run sortArgs s).indices 114312=output+4*n := by
  simp [sortArgs,run,applyAssignment,destination,value,h.count,h.first,h.second,h.zero]
theorem ctor_args_values (n source output D : ℕ) (s : MachineState) (h : Params n source output D s) :
    NLAFastL1TreeConstructorZero.Params n (2^D) (s.indices 114352) (output+7*n) (run ctorArgs s) := by
  constructor <;> simp [ctorArgs,run,applyAssignment,destination,value,h.count,h.power,h.tree,h.zero]
theorem sweep_args_values (n source output D : ℕ) (s : MachineState) (h : Params n source output D s) :
    NLAFastL1SweepData.Inputs n (s.indices 114352) output (output+7*n) D (run sweepArgs s) := by
  constructor <;> simp [sweepArgs,run,applyAssignment,destination,value,h.count,h.power,h.output_base,h.tree,h.zero,h.one]

end NLAFastL1PhaseData
end
