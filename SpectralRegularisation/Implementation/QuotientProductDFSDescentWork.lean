module

public import SpectralRegularisation.Implementation.QuotientProductDFSDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSDescent
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAQuotientProductDFSProgram NLAQuotientProductDFSCalls NLAQuotientProductDFSCached
open NLAQuotientProductBFSShape

theorem descend_execution (hRoot arenaRoot aRoot bRoot h arena S q : ℕ)
    (s : MachineState) (hp : s.pc=address 19) (hg : Globals hRoot arenaRoot aRoot bRoot s)
    (hn : NodeData h arena S s) (hq : s.indices 73106=q) :
    ∃u,execute dfsProgram 12 s=some u ∧ u.pc=address 1 ∧
      u.indices 73100=nextExponent h ∧ u.indices 73102=arena+256*2^h ∧
      u.indices 73103=2*S+h%2 ∧
      u.indices 73104=arena+4*2^h+2*q*coefficientDim h ∧
      u.indices 73105=arena+12*2^h+2*q*coefficientDim h ∧
      u.memory=Function.update s.memory (arena+44*2^h) (q:ℝ) ∧
      u.registers=Function.update s.registers 0 (q:ℝ) ∧
      (∀i,73000 ≤ i → i<73100 → u.indices i=s.indices i) ∧
      (∀i,74000 ≤ i → u.indices i=s.indices i) := by
 obtain ⟨he,hh⟩:=storeCounter_correct {s with pc:=0} rfl
 let v:=callResult 19 20 (storedCounter {s with pc:=0})
 have heStore:=execute_call 19 20 storeCounterProgram (by decide) rfl s
  (storedCounter {s with pc:=0}) hp 2 he hh
 have hvg : Globals hRoot arenaRoot aRoot bRoot v :=
  globals_transfer hRoot arenaRoot aRoot bRoot s v hg (fun _ _ _=>rfl)
 have hvn : NodeData h arena S v := node_transfer h arena S s v hn (fun _ _=>rfl)
 have hvq : v.indices 73106=q:=hq
 let u:=prepared 20 1 descendAssignments v
 have heDescend:=setup_execution 20 1 descendAssignments (by decide) rfl v rfl
 have hd0:=descend_ready hRoot arenaRoot aRoot bRoot h arena S q v hvg hvn hvq
 have hd : u.indices 73100=nextExponent h ∧ u.indices 73102=arena+256*2^h ∧
      u.indices 73103=2*S+h%2 ∧
      u.indices 73104=arena+4*2^h+2*q*coefficientDim h ∧
      u.indices 73105=arena+12*2^h+2*q*coefficientDim h := by
  simpa only [u,prepared_indices] using hd0
 have hm : v.memory=Function.update s.memory (s.indices 73120) (s.indices 73106:ℝ) := by
  change (callResult 19 20 (storedCounter {s with pc:=0})).memory=_
  rw [callResult_memory]
  rfl
 have hr : v.registers=Function.update s.registers 0 (s.indices 73106:ℝ) := by
  change (callResult 19 20 (storedCounter {s with pc:=0})).registers=_
  rw [callResult_reals]
  rfl
 refine ⟨u,?_,rfl,hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,hd.2.2.2.2,?_,?_,?_,?_⟩
 · have ht : (2+1)+(descendAssignments.length+1)=12:=by decide
   rw [←ht,execute_add,heStore,Option.bind_some]
   exact heDescend
 · rw [show u.memory=v.memory from prepared_memory 20 1 descendAssignments v,hm,
    hn.shape.headerPtr_eq,hq]
 · rw [show u.registers=v.registers from prepared_reals 20 1 descendAssignments v,hr,hq]
 · intro i hil hir
   rw [show u.indices=(run descendAssignments v).indices from prepared_indices 20 1 descendAssignments v]
   exact phase_global_frame descendAssignments (by simp [PhaseAssignments]) v i hil hir
 · intro i hii
   rw [show u.indices=(run descendAssignments v).indices from prepared_indices 20 1 descendAssignments v]
   exact phase_high_frame descendAssignments (by simp [PhaseAssignments]) v i hii

end NLAQuotientProductDFSDescent
