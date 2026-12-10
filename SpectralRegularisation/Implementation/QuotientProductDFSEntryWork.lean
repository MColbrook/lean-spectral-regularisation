module

public import SpectralRegularisation.Implementation.QuotientProductDFSDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSEntry
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAQuotientProductDFSProgram NLAQuotientProductDFSCalls NLAQuotientProductDFSCached

theorem root_initialization (h arena a b : ℕ) (s : MachineState) (hp : s.pc=address 0)
    (hh : s.indices 73100=h) (ha : s.indices 73102=arena)
    (hA : s.indices 73104=a) (hB : s.indices 73105=b) :
    ∃u,execute dfsProgram 12 s=some u ∧ u.pc=address 1 ∧ Globals h arena a b u ∧
      u.indices 73100=h ∧ u.indices 73102=arena ∧ u.indices 73104=a ∧ u.indices 73105=b ∧
      u.indices 73103=1 ∧ u.memory=s.memory ∧ u.registers=s.registers ∧
      (∀i,74000 ≤ i → u.indices i=s.indices i) := by
 let u:=prepared 0 1 rootAssignments s
 have he:=setup_execution 0 1 rootAssignments (by decide) rfl s hp
 have hd:=root_ready h arena a b s hh ha hA hB
 have hi : u.indices=(run rootAssignments s).indices:=prepared_indices 0 1 rootAssignments s
 refine ⟨u,?_,rfl,?_,?_,?_,?_,?_,?_,prepared_memory 0 1 rootAssignments s,
  prepared_reals 0 1 rootAssignments s,?_⟩
 · simpa [u,rootAssignments] using he
 · exact globals_transfer h arena a b _ u hd.1 (fun i _ _=>congrFun hi i)
 · exact (congrFun hi _).trans hd.2.1
 · exact (congrFun hi _).trans hd.2.2.1
 · exact (congrFun hi _).trans hd.2.2.2.1
 · exact (congrFun hi _).trans hd.2.2.2.2.1
 · exact (congrFun hi _).trans hd.2.2.2.2.2
 · intro i hii
   rw [hi]
   apply run_index_outside
   intro x hx
   have hd : ∀x∈rootAssignments,destination x<74000 := by simp [rootAssignments,destination]
   have hdx:=hd x hx
   omega

theorem node_entry (hRoot arenaRoot aRoot bRoot h arena S a b : ℕ)
    (s : MachineState) (hp : s.pc=address 1) (hg : Globals hRoot arenaRoot aRoot bRoot s)
    (hh : s.indices 73100=h) (ha : s.indices 73102=arena) (hS : s.indices 73103=S)
    (hA : s.indices 73104=a) (hB : s.indices 73105=b) :
    ∃u,execute dfsProgram (NLAQuotientProductShapeRoot.shapeClock h+1) s=some u ∧
      u.pc=address 2 ∧ Globals hRoot arenaRoot aRoot bRoot u ∧ NodeData h arena S u ∧
      u.indices 73104=a ∧ u.indices 73105=b ∧ u.memory=s.memory ∧ u.registers=s.registers ∧
      (∀i,74000 ≤ i → u.indices i=s.indices i) := by
 obtain ⟨z,he,hhz,_hzpc,hr,hf⟩:=
  NLAQuotientProductShapeRoot.shapeProgram_correct h arena {s with pc:=0} rfl hh ha
 let u:=callResult 1 2 z
 have heCall:=execute_call 1 2 NLAQuotientProductShapeProgram.shapeProgram
  (by decide) rfl s z hp _ he hhz
 have hframe : ∀i,NLAQuotientProductShapeCached.Protected i → u.indices i=s.indices i :=
  hf.indexFrame
 refine ⟨u,heCall,rfl,?_,?_,?_,?_,hf.memory_eq,hf.reals_eq,?_⟩
 · exact globals_transfer hRoot arenaRoot aRoot bRoot s u hg (fun i hil hir=>
    hframe i (by simp only [NLAQuotientProductShapeCached.Protected];omega))
 · exact ⟨shape_transfer h arena z u hr (fun _ _=>rfl),
    (hframe _ (by simp [NLAQuotientProductShapeCached.Protected])).trans hS⟩
 · exact (hframe _ (by simp [NLAQuotientProductShapeCached.Protected])).trans hA
 · exact (hframe _ (by simp [NLAQuotientProductShapeCached.Protected])).trans hB
 · intro i hii
   exact hframe i (by simp only [NLAQuotientProductShapeCached.Protected];omega)

end NLAQuotientProductDFSEntry
