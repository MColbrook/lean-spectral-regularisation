module

public import SpectralRegularisation.Implementation.QuotientProductWrapperCallsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductWrapperCached
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAQuotientProductWrapperProgram NLAQuotientProductWrapperCalls

structure Core (P a b out : ℕ) (s : MachineState) : Prop where
 count_eq : s.indices 76000=P
 left_eq : s.indices 76001=a
 right_eq : s.indices 76002=b
 output_eq : s.indices 76003=out
 pad_eq : s.indices 76004=out+4*P
 zero_eq : s.indices 76090=0
 one_eq : s.indices 76091=1
 two_eq : s.indices 76092=2
 four_eq : s.indices 76093=4
 scratch_eq : s.indices 76094=2048

structure Cached (P a b out h N : ℕ) (s : MachineState) extends Core P a b out s : Prop where
 level_eq : s.indices 76005=h
 capacity_eq : s.indices 76006=N
 rightPad_eq : s.indices 76007=out+4*P+2*N
 arena_eq : s.indices 76008=out+4*P+4*N

theorem core_transfer (P a b out : ℕ) (s u : MachineState) (hc : Core P a b out s)
    (hi : ∀i,76000 ≤ i → u.indices i=s.indices i) : Core P a b out u := by
 constructor
 · exact (hi _ (by decide)).trans hc.count_eq
 · exact (hi _ (by decide)).trans hc.left_eq
 · exact (hi _ (by decide)).trans hc.right_eq
 · exact (hi _ (by decide)).trans hc.output_eq
 · exact (hi _ (by decide)).trans hc.pad_eq
 · exact (hi _ (by decide)).trans hc.zero_eq
 · exact (hi _ (by decide)).trans hc.one_eq
 · exact (hi _ (by decide)).trans hc.two_eq
 · exact (hi _ (by decide)).trans hc.four_eq
 · exact (hi _ (by decide)).trans hc.scratch_eq

theorem cached_transfer (P a b out h N : ℕ) (s u : MachineState)
    (hc : Cached P a b out h N s) (hi : ∀i,76000 ≤ i → u.indices i=s.indices i) :
    Cached P a b out h N u := by
 refine ⟨core_transfer P a b out s u hc.toCore hi,?_,?_,?_,?_⟩
 · exact (hi _ (by decide)).trans hc.level_eq
 · exact (hi _ (by decide)).trans hc.capacity_eq
 · exact (hi _ (by decide)).trans hc.rightPad_eq
 · exact (hi _ (by decide)).trans hc.arena_eq

theorem setup_ready (P a b out : ℕ) (s : MachineState)
    (hP : s.indices 0=P) (ha : s.indices 15=a) (hb : s.indices 16=b) (ho : s.indices 17=out) :
    Core P a b out (run setupAssignments s) ∧ (run setupAssignments s).indices 1004=P := by
 constructor
 · constructor <;> simp [setupAssignments,run,applyAssignment,value,destination,hP,ha,hb,ho] <;> ring
 · simp [setupAssignments,run,applyAssignment,value,destination,hP]

theorem layout_ready (P a b out h N : ℕ) (s : MachineState)
    (hc : Core P a b out s) (h64 : s.indices 64=N) (h65 : s.indices 65=h) :
    Cached P a b out h N (run layoutAssignments s) := by
 constructor
 · constructor <;> simp [layoutAssignments,run,applyAssignment,value,destination,
    hc.count_eq,hc.left_eq,hc.right_eq,hc.output_eq,hc.pad_eq,hc.zero_eq,hc.one_eq,
    hc.two_eq,hc.four_eq,hc.scratch_eq]
 · simp [layoutAssignments,run,applyAssignment,value,destination,h65,hc.zero_eq]
 · simp [layoutAssignments,run,applyAssignment,value,destination,h64,hc.zero_eq]
 · simp [layoutAssignments,run,applyAssignment,value,destination,h64,hc.zero_eq,hc.two_eq,hc.pad_eq]
   ring
 · simp [layoutAssignments,run,applyAssignment,value,destination,h64,hc.zero_eq,hc.four_eq,hc.pad_eq]
   ring

def LowAssignments (xs : List Assignment) : Prop :=
 (∃a b,xs=padAssignments a b) ∨ xs=dfsAssignments ∨ xs=copyAssignments

theorem low_frame (xs : List Assignment) (hx : LowAssignments xs) (s : MachineState)
    (i : ℕ) (hi : 76000 ≤ i) : (run xs s).indices i=s.indices i := by
 apply run_index_outside
 intro x hmem
 have hd : ∀x∈xs,destination x<76000 := by
  rcases hx with ⟨a,b,rfl⟩|rfl|rfl <;> simp [padAssignments,dfsAssignments,copyAssignments,destination]
 have hdx:=hd x hmem
 omega

theorem pad_ready (P a b out h N input output source target : ℕ) (s : MachineState)
    (hc : Cached P a b out h N s) (hinput : 76000 ≤ input) (houtput : 76000 ≤ output)
    (hs : s.indices input=source) (ht : s.indices output=target) :
    let u:=run (padAssignments input output) s
    u.indices 0=N ∧ u.indices 1=P ∧ u.indices 16=source ∧ u.indices 17=target := by
 simp [padAssignments,run,applyAssignment,value,destination,hc.capacity_eq,hc.count_eq,
   hc.zero_eq,hs,ht,show input≠0 by omega,show input≠1 by omega,
   show output≠0 by omega,show output≠1 by omega,show output≠16 by omega]

theorem dfs_ready (P a b out h N : ℕ) (s : MachineState) (hc : Cached P a b out h N s) :
    let u:=run dfsAssignments s
    u.indices 73100=h ∧ u.indices 73102=out+4*P+4*N ∧
    u.indices 73104=out+4*P ∧ u.indices 73105=out+4*P+2*N := by
 simp [dfsAssignments,run,applyAssignment,value,destination,hc.level_eq,hc.arena_eq,
  hc.pad_eq,hc.rightPad_eq,hc.zero_eq]

theorem copy_ready (P a b out h N : ℕ) (s : MachineState) (hc : Cached P a b out h N s) :
    let u:=run copyAssignments s
    u.indices 0=2*P ∧ u.indices 16=out+4*P+4*N ∧ u.indices 17=out ∧ u.indices 20=1 := by
 simp [copyAssignments,run,applyAssignment,value,destination,hc.count_eq,hc.arena_eq,
  hc.output_eq,hc.one_eq,hc.zero_eq,hc.two_eq]
 ring

theorem return_ready (P a b out : ℕ) (s : MachineState) (hc : Core P a b out s) :
    let u:=run returnAssignments s
    u.indices 0=2*P ∧ u.indices 15=out ∧ u.indices 16=out+4*P+2048*P ∧
      u.indices 17=out+4*P+2048*P ∧ u.indices 18=out+4*P+2048*P := by
 simp [returnAssignments,run,applyAssignment,value,destination,hc.count_eq,hc.output_eq,
  hc.zero_eq,hc.two_eq,hc.four_eq,hc.scratch_eq]
 constructor <;> ring

theorem return_high (s : MachineState) (i : ℕ) (hi : 76200 ≤ i) :
    (run returnAssignments s).indices i=s.indices i := by
 apply run_index_outside
 intro x hx
 have hd : ∀x∈returnAssignments,destination x<76200 := by simp [returnAssignments,destination]
 have hh:=hd x hx
 omega

theorem setup_high (s : MachineState) (i : ℕ) (hi : 76200 ≤ i) :
    (run setupAssignments s).indices i=s.indices i := by
 apply run_index_outside
 intro x hx
 have hd : ∀x∈setupAssignments,destination x<76200 := by simp [setupAssignments,destination]
 have hh:=hd x hx
 omega

end NLAQuotientProductWrapperCached
