module

public import SpectralRegularisation.Implementation.QuotientFFTStageCallsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTStageCached
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAQuotientFFTStageProgram

structure Cached (D M g step source output t j : ℕ) (s : MachineState) : Prop where
  dim_eq : s.indices 55200=D
  width_eq : s.indices 55201=M
  groups_eq : s.indices 55202=g
  step_eq : s.indices 55203=step
  source_eq : s.indices 55204=source
  output_eq : s.indices 55205=output
  outer_eq : s.indices 55206=t
  inner_eq : s.indices 55207=j
  words_eq : s.indices 55210=2*D
  doubled_eq : s.indices 55211=2*M
  shiftbase_eq : s.indices 55215=step*g
  halfway_eq : s.indices 55217=g*M
  zero_eq : s.indices 55290=0
  one_eq : s.indices 55291=1
  two_eq : s.indices 55292=2

theorem setup_cached (D M g step source output : ℕ) (s : MachineState)
    (hD : s.indices 55100=D) (hM : s.indices 55101=M) (hg : s.indices 55102=g)
    (hs : s.indices 55103=step) (hsrc : s.indices 55104=source) (hout : s.indices 55105=output) :
    Cached D M g step source output 0 0 (run setupAssignments s) := by
  constructor <;> simp [setupAssignments,run,applyAssignment,value,destination,hD,hM,hg,hs,hsrc,hout,Nat.mul_comm]

theorem cached_transfer (D M g step source output t j : ℕ) (s u : MachineState)
    (h : Cached D M g step source output t j s)
    (hi : ∀i,i ∈ ([55200,55201,55202,55203,55204,55205,55206,55207,55210,55211,55215,55217,55290,55291,55292]:List ℕ) →
      u.indices i=s.indices i) : Cached D M g step source output t j u := by
  exact ⟨(hi 55200 (by simp)).trans h.dim_eq,(hi 55201 (by simp)).trans h.width_eq,
    (hi 55202 (by simp)).trans h.groups_eq,(hi 55203 (by simp)).trans h.step_eq,
    (hi 55204 (by simp)).trans h.source_eq,(hi 55205 (by simp)).trans h.output_eq,
    (hi 55206 (by simp)).trans h.outer_eq,(hi 55207 (by simp)).trans h.inner_eq,
    (hi 55210 (by simp)).trans h.words_eq,(hi 55211 (by simp)).trans h.doubled_eq,
    (hi 55215 (by simp)).trans h.shiftbase_eq,(hi 55217 (by simp)).trans h.halfway_eq,
    (hi 55290 (by simp)).trans h.zero_eq,(hi 55291 (by simp)).trans h.one_eq,
    (hi 55292 (by simp)).trans h.two_eq⟩

theorem leaf_cached (D M g step source output t j : ℕ) (s : MachineState)
    (h : Cached D M g step source output t j s) :
    Cached D M g step source output t j (run leafAssignments s) := by
  apply cached_transfer D M g step source output t j s _ h
  intro i hi
  apply run_index_outside
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  simp only [leafAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  have hd : destination a=55216 ∨ 62000 ≤ destination a := by
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [destination]
  omega

theorem leaf_ready (D M g step source output t j : ℕ) (s : MachineState)
    (h : Cached D M g step source output t j s) :
    let u:=run leafAssignments s
    u.indices 62000=D ∧ u.indices 62001=step*(g*j) ∧
      u.indices 62002=source+(t*M+j)*(2*D) ∧
      u.indices 62003=source+((t+g)*M+j)*(2*D) ∧
      u.indices 62004=output+(t*(2*M)+j)*(2*D) ∧
      u.indices 62005=output+(t*(2*M)+j+M)*(2*D) := by
  dsimp only
  simp [leafAssignments,run,applyAssignment,value,destination,h.dim_eq,h.width_eq,h.groups_eq,
    h.step_eq,h.source_eq,h.output_eq,h.outer_eq,h.inner_eq,h.words_eq,h.doubled_eq,
    h.shiftbase_eq,h.halfway_eq,h.zero_eq,h.one_eq,h.two_eq]
  constructor <;> ring_nf <;> simp

theorem reset_cached (D M g step source output t j : ℕ) (s : MachineState)
    (h : Cached D M g step source output t j s) :
    Cached D M g step source output t 0 (run resetAssignments s) := by
  constructor <;> simp [resetAssignments,run,applyAssignment,value,destination,h.dim_eq,h.width_eq,
    h.groups_eq,h.step_eq,h.source_eq,h.output_eq,h.outer_eq,h.words_eq,h.doubled_eq,
    h.shiftbase_eq,h.halfway_eq,h.zero_eq,h.one_eq,h.two_eq]

theorem bump_inner_cached (leaf : Program) (D M g step source output t j : ℕ) (s : MachineState)
    (h : Cached D M g step source output t j s) :
    Cached D M g step source output t (j+1) (countedLoopBump s 55207 55291 (address leaf 3)) := by
  constructor <;> simp [countedLoopBump,h.dim_eq,h.width_eq,h.groups_eq,h.step_eq,h.source_eq,
    h.output_eq,h.outer_eq,h.inner_eq,h.words_eq,h.doubled_eq,h.shiftbase_eq,h.halfway_eq,
    h.zero_eq,h.one_eq,h.two_eq]

theorem bump_outer_cached (leaf : Program) (D M g step source output t j : ℕ) (s : MachineState)
    (h : Cached D M g step source output t j s) :
    Cached D M g step source output (t+1) j (countedLoopBump s 55206 55291 (address leaf 1)) := by
  constructor <;> simp [countedLoopBump,h.dim_eq,h.width_eq,h.groups_eq,h.step_eq,h.source_eq,
    h.output_eq,h.outer_eq,h.inner_eq,h.words_eq,h.doubled_eq,h.shiftbase_eq,h.halfway_eq,
    h.zero_eq,h.one_eq,h.two_eq]

end NLAQuotientFFTStageCached
