module

public import SpectralRegularisation.Implementation.QuotientProductDFSDataWork
public import SpectralRegularisation.Implementation.QuotientProductDFSSmallCallsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSEffects
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAQuotientProductDFSProgram NLAQuotientProductDFSCalls NLAQuotientProductDFSCached

structure ControlFrame (s u : MachineState) : Prop where
 memory_eq : u.memory=s.memory
 realFrame : ∀i,2 ≤ i → u.registers i=s.registers i
 globalFrame : ∀i,73000 ≤ i → i<73100 → u.indices i=s.indices i
 indexFrame : ∀i,74000 ≤ i → u.indices i=s.indices i

theorem control_trans (s u v : MachineState) (hs : ControlFrame s u) (hu : ControlFrame u v) :
    ControlFrame s v := by
 exact ⟨hu.memory_eq.trans hs.memory_eq,
  fun i hi=>(hu.realFrame i hi).trans (hs.realFrame i hi),
  fun i hil hir=>(hu.globalFrame i hil hir).trans (hs.globalFrame i hil hir),
  fun i hi=>(hu.indexFrame i hi).trans (hs.indexFrame i hi)⟩

theorem control_globals (h arena a b : ℕ) (s u : MachineState)
    (hg : Globals h arena a b s) (hf : ControlFrame s u) : Globals h arena a b u :=
 globals_transfer h arena a b s u hg hf.globalFrame

theorem prepared_control (k next : ℕ) (xs : List Assignment) (hx : PhaseAssignments xs)
    (s : MachineState) : ControlFrame s (prepared k next xs s) := by
 refine ⟨prepared_memory k next xs s,?_,?_,?_⟩
 · intro i _hi
   exact congrFun (prepared_reals k next xs s) i
 · intro i hil hir
   rw [prepared_indices]
   exact phase_global_frame xs hx s i hil hir
 · intro i hi
   rw [prepared_indices]
   exact phase_high_frame xs hx s i hi

theorem leaf_control (s u : MachineState) (hf : NLAQuotientProductDFSSmallCalls.Frame s u) :
    ControlFrame s u := by
 exact ⟨hf.memory_eq,fun i _=>congrFun hf.reals_eq i,
  fun i hil _=>hf.indexFrame i (by omega),fun i hi=>hf.indexFrame i (by omega)⟩

theorem shape_control (s u : MachineState) (hf : NLAQuotientProductShapeEffects.Effect s u) :
    ControlFrame s u := by
 refine ⟨hf.memory_eq,fun i _=>congrFun hf.reals_eq i,?_,?_⟩
 · intro i hil hir
   apply hf.indexFrame
   simp only [NLAQuotientProductShapeCached.Protected]
   omega
 · intro i hi
   apply hf.indexFrame
   simp only [NLAQuotientProductShapeCached.Protected]
   omega

theorem prepared_index_if (k next : ℕ) (xs : List Assignment) (s : MachineState) (i : ℕ)
    (hi : ∀x∈xs,i ≠ destination x) :
    (prepared k next xs s).indices i=s.indices i := by
 rw [prepared_indices]
 exact run_index_outside xs s i hi

theorem node_after_low (h arena S k next : ℕ) (xs : List Assignment)
    (hx : xs=baseAssignments ∨ (∃a b,xs=packAssignments a b) ∨
      (∃a,xs=fftAssignments a) ∨ (∃a,xs=copyAssignments a) ∨ xs=decoderAssignments)
    (s : MachineState) (hn : NodeData h arena S s) :
    NodeData h arena S (prepared k next xs s) := by
 apply node_transfer h arena S s _ hn
 intro i hi
 rw [prepared_indices]
 exact low_assignments xs hx s i (by have :=nodeKey_high i hi;omega)

theorem nodeKey_ne_counter (i : ℕ) (hi : NodeKey i) : i ≠ 73106 := by
 simp only [NodeKey,ShapeKey,NLAQuotientProductShapeCached.BlockKey,
  NLAQuotientProductShapeCached.HalfKey,NLAQuotientProductShapeCached.CountKey,
  NLAQuotientProductShapeCached.CoreKey] at hi
 omega

theorem node_after_fold (h arena S k next : ℕ) (s : MachineState) (hn : NodeData h arena S s) :
    NodeData h arena S (prepared k next foldAssignments s) := by
 apply node_transfer h arena S s _ hn
 intro i hi
 apply prepared_index_if
 have hil:=nodeKey_high i hi
 have hne:=nodeKey_ne_counter i hi
 intro x hx
 have hd : ∀x∈foldAssignments,destination x<73000 ∨ destination x=73106 ∨ destination x=73802 := by
  simp [foldAssignments,destination]
 have hdx:=hd x hx
 simp only [NodeKey,ShapeKey] at hi
 omega

end NLAQuotientProductDFSEffects
