module

public import SpectralRegularisation.Implementation.NaturalIndexSSAWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! Fixed metadata-only ABI conversion from initial root/reference words
to the rectangular cofactor/candidate caller. Q and S both use the known
flat pointer17. The candidate ABI is19=queries,20=X0,21=W0; current B is
cached separately. Every saved pointer precedes its low-field overwrite.
No array, REAL register or source mathematical certificate is modified. -/
noncomputable section
set_option autoImplicit false
namespace NLARootInitialCandidateMarshal
open DeterministicSpectralRegularisation NLANaturalIndexCode NLANaturalIndexSSA
  NLAUniformMatrixScheduler

def cacheMap : List (ℕ×ℕ) := [
  (115001,0),(115002,1),(115010,91010),(115015,15),(115016,16),
  (115017,17),(115018,18),(115019,19),(115020,20),(115021,21),
  (115022,96081),(115031,31),(115045,4500)]

def saveAssignments : List Assignment := .literal 115000 0::
  cacheMap.map (fun x=>.add x.1 x.2 115000)

def publishAssignments : List Assignment := [
  .add 16 115017 115000,.add 17 115016 115000,.add 18 115017 115000,
  .add 19 115022 115000,.add 20 115019 115000,.add 21 115020 115000,
  .literal 1 1,.literal 2 1]

def saved (s : MachineState) : MachineState := run saveAssignments {s with pc:=0}

def published (s : MachineState) : MachineState := run publishAssignments {saved s with pc:=0}

def sources : List Program := [program saveAssignments,program publishAssignments]
def size : ℕ := (sources.map List.length).sum
def marshalProgram : Program := chainCode sources 0 size++[.halt]

theorem lengths : saveAssignments.length=14 ∧ publishAssignments.length=8 := by decide
theorem save_safe : Safe saveAssignments := by decide
theorem publish_safe : Safe publishAssignments := by decide

theorem program_halted (s : MachineState) (hp : s.pc=size) : Halted marshalProgram s := by
  have h:=instruction_at_prefix (chainCode sources 0 size) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,marshalProgram,hp,size] using h

theorem save_frame (s : MachineState) (i : ℕ) (hi : i<115000 ∨ 115046 ≤ i) :
    (saved s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [saveAssignments,cacheMap,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [destination] <;> omega

theorem publish_frame (s : MachineState) (i : ℕ) (hi : i∉[1,2,16,17,18,19,20,21]) :
    (run publishAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [publishAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [destination] <;> intro heq <;> apply hi <;> simp [heq]

theorem save_values (s : MachineState) :
    (saved s).indices 115000=0 ∧
      ∀ d i,(d,i)∈cacheMap → (saved s).indices d=s.indices i := by
  have eqs:=run_equations saveAssignments save_safe {s with pc:=0}
  have hz : (saved s).indices 115000=0 := by
    simpa only [saved,destination,value] using eqs (.literal 115000 0) (by simp [saveAssignments])
  refine ⟨hz,?_⟩
  intro d i hi
  have hiLow : i<115000 := by
    simp only [cacheMap,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hi
    omega
  have hm : Assignment.add d i 115000 ∈ saveAssignments := by
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨(d,i),hi,rfl⟩
  have h:=eqs (.add d i 115000) hm
  change (saved s).indices d=(saved s).indices i+(saved s).indices 115000 at h
  rw [save_frame s i (Or.inl hiLow),hz,Nat.add_zero] at h
  exact h

end NLARootInitialCandidateMarshal
end
