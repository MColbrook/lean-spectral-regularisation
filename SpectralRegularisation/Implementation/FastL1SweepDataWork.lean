module

public import SpectralRegularisation.Implementation.FastL1SweepCandidatesWork
public import SpectralRegularisation.Implementation.FastL1SweepLoadMeaningWork
public import SpectralRegularisation.Implementation.FastL1SweepRouteWork
public import SpectralRegularisation.Implementation.FastL1SweepGapWriteWork

@[expose] public section

/-! History invariants for the actual two-counter sweep. These are
callee invariants derived from generation, sorting and tree construction,
and never additional assumptions of the raw nearest-neighbor endpoint. -/
noncomputable section
set_option autoImplicit false
namespace NLAFastL1SweepData
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFastL1Record NLAFastL1RecordMemory
  NLAFastL1TreeParentLoopData NLAFastL1TreeMeaning NLAFastL1GeneratedPointMath
  NLAFastL1SweepCandidates NLAFastL1SweepOutputMath NLAFastL1SweepPrefixMath NLAFastL1SweepProgram

structure Inputs (n xBase outBase treeBase D : ℕ) (s : MachineState) : Prop where
  count : s.indices 114700=n
  x_base : s.indices 114701=xBase
  out_base : s.indices 114702=outBase
  insert_base : s.indices 114500=treeBase
  insert_limit : s.indices 114501=2^D-1
  query_base : s.indices 114600=treeBase
  query_limit : s.indices 114601=2^D-1

structure Params (n xBase outBase treeBase D : ℕ) (s : MachineState) : Prop where
  inputs : Inputs n xBase outBase treeBase D s
  zero : s.indices 114710=0
  one : s.indices 114711=1
  two : s.indices 114712=2
  three : s.indices 114713=3
  real_zero : s.registers 23=0

structure Shared (n xBase outBase treeBase D source : ℕ) (original : ℕ → ℝ) (sx sy : ℝ)
    (xs ys : List Record) (xLabels yLabels : ℕ → ℕ) (baseline : ℕ → ℝ) (i k : ℕ) (s : MachineState) : Prop where
  params : Params n xBase outBase treeBase D s
  query_position : s.indices 114703=i
  insert_position : s.indices 114704=k
  query_pointer : s.indices 114705=xBase+3*i
  insert_pointer : s.indices 114706=xBase+3*k
  query_bound : i ≤ n
  insert_bound : k ≤ n
  read_x : ReadsRows s.memory xBase xs
  boundaries : Boundaries (2^D) ys treeBase 0 s.memory
  tree : Full D n treeBase yLabels (score original source sx sy) (inserted xLabels k) s.memory
  outputs : Processed n i outBase xLabels (score original source sx sy) baseline
    (candidates n source original sx sy) s.memory

structure Outer (n xBase outBase treeBase D source : ℕ) (original : ℕ → ℝ) (sx sy : ℝ)
    (xs ys : List Record) (xLabels yLabels : ℕ → ℕ) (baseline : ℕ → ℝ) (i k : ℕ) (s : MachineState) : Prop where
  shared : Shared n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k s
  included : i<n → ∀ j,j<k → key (xs.getD j NLAFastL1TreeNodes.defaultRecord) ≤ key (xs.getD i NLAFastL1TreeNodes.defaultRecord)

structure Inner (n xBase outBase treeBase D source : ℕ) (original : ℕ → ℝ) (sx sy : ℝ)
    (xs ys : List Record) (xLabels yLabels : ℕ → ℕ) (baseline : ℕ → ℝ) (i k : ℕ) (s : MachineState) : Prop where
  shared : Shared n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k s
  query_valid : i<n
  threshold : s.registers 18=key (xs.getD i NLAFastL1TreeNodes.defaultRecord)
  query_score : s.registers 19=score original source sx sy (xLabels i)
  included : ∀ j,j<k → key (xs.getD j NLAFastL1TreeNodes.defaultRecord) ≤ key (xs.getD i NLAFastL1TreeNodes.defaultRecord)

theorem inputs_pc {n xBase outBase treeBase D : ℕ} {s : MachineState}
    (h : Inputs n xBase outBase treeBase D s) (pc : ℕ) : Inputs n xBase outBase treeBase D {s with pc:=pc}:={h with}

theorem params_pc {n xBase outBase treeBase D : ℕ} {s : MachineState}
    (h : Params n xBase outBase treeBase D s) (pc : ℕ) : Params n xBase outBase treeBase D {s with pc:=pc}:=
  {h with inputs:=inputs_pc h.inputs pc}

theorem shared_pc {n xBase outBase treeBase D source : ℕ} {original : ℕ → ℝ} {sx sy : ℝ}
    {xs ys : List Record} {xLabels yLabels : ℕ → ℕ} {baseline : ℕ → ℝ} {i k : ℕ} {s : MachineState}
    (h : Shared n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k s)
    (pc : ℕ) : Shared n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels
      baseline i k {s with pc:=pc}:={h with params:=params_pc h.params pc}

theorem outer_pc {n xBase outBase treeBase D source : ℕ} {original : ℕ → ℝ} {sx sy : ℝ}
    {xs ys : List Record} {xLabels yLabels : ℕ → ℕ} {baseline : ℕ → ℝ} {i k : ℕ} {s : MachineState}
    (h : Outer n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k s)
    (pc : ℕ) : Outer n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k {s with pc:=pc}:=
  {h with shared:=shared_pc h.shared pc}

theorem inner_pc {n xBase outBase treeBase D source : ℕ} {original : ℕ → ℝ} {sx sy : ℝ}
    {xs ys : List Record} {xLabels yLabels : ℕ → ℕ} {baseline : ℕ → ℝ} {i k : ℕ} {s : MachineState}
    (h : Inner n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k s)
    (pc : ℕ) : Inner n xBase outBase treeBase D source original sx sy xs ys xLabels yLabels baseline i k {s with pc:=pc}:=
  {h with shared:=shared_pc h.shared pc}

theorem setup_params (n xBase outBase treeBase D : ℕ) (s : MachineState)
    (h : Inputs n xBase outBase treeBase D s) : Params n xBase outBase treeBase D (setupState s) := by
  have hInputs : Inputs n xBase outBase treeBase D (setupState s):=by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    all_goals simp [setupState,setupAssignments,run,applyAssignment,destination,value,
      h.count,h.x_base,h.out_base,h.insert_base,h.insert_limit,h.query_base,h.query_limit]
  refine {
    inputs:=hInputs
    zero:=?_
    one:=?_
    two:=?_
    three:=?_
    real_zero:=?_}
  all_goals simp [setupState,setupAssignments,run,applyAssignment,destination,value]

end NLAFastL1SweepData
end
