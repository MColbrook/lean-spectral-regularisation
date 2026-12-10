module

/- Attributed higher-client port of ScalarCauchyEvaluationMetadataWork; original guarded
source SHA256 2f8c4ce399bd1272fab8aa1836006d06e2fbb5038abf66c987756d739a87a80a. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyEvaluationDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyEvaluationMetadata
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientScalarCauchyEvaluationProgram NLAFFTClientScalarCauchyEvaluationData
open NLAPolynomialProductTreeLayout NLAFFTClientPolynomialWeightedTreeInvariant NLAFFTClientScalarCauchyNumeratorSetup

def denominatorSource (k m B : ℕ) : ℕ :=
  levelBase (treeBase m B) (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m)

def numeratorSource (k m B : ℕ) : ℕ :=
  levelBase (weightedBase k (treeBase m B) (Nat.clog 2 m))
    (2*(67*k+4)) (Nat.clog 2 m) (Nat.clog 2 m)

def prepared (k b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
  callResult k b next (run args {s with pc:=0})

theorem setup_execution (k b next : ℕ) (args : List Assignment) (hb : b<12)
    (hBlock : block k b=call k b next (program args)) (s : MachineState)
    (hpc : s.pc=address k b) :
    execute (rootProgram k) (args.length+1) s=some (prepared k b next args s) := by
  obtain ⟨he,hh,hp⟩:=program_correct args {s with pc:=0} rfl
  exact execute_call k b next (program args) hb hBlock s _ hpc args.length he hh

theorem prepared_memory (k b next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared k b next args s).memory=s.memory := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  rw [run_memory]

theorem prepared_registers (k b next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared k b next args s).registers=s.registers := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  rw [run_reals]

theorem prepared_index (k b next r : ℕ) (args : List Assignment) (s : MachineState)
    (hOut : ∀ a∈args,r≠destination a) : (prepared k b next args s).indices r=s.indices r := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  exact run_index_outside args {s with pc:=0} r hOut

structure Cached (m points a b B : ℕ) (s : MachineState) : Prop where
  count : s.indices 42300=m
  nodes : s.indices 42301=points
  left : s.indices 42302=a
  right : s.indices 42303=b
  arena : s.indices 42304=B
  zero : s.indices 42320=0

structure Geometry (k m points a b B : ℕ) (s : MachineState) : Prop extends Cached m points a b B s where
  one : s.indices 42321=1
  two : s.indices 42322=2
  factor : s.indices 42323=134*k+24
  capacity : s.indices 42310=NLAFFTClientScalarCauchyEvaluationData.capacity m
  denominator : s.indices 42311=denominatorSource k m B
  numerator : s.indices 42312=numeratorSource k m B
  nodeBase : s.indices 42313=NLAFFTClientScalarCauchyEvaluationData.nodeBase k m B
  samples : s.indices 42314=NLAFFTClientScalarCauchyEvaluationData.samples m
  firstArena : s.indices 42316=NLAFFTClientScalarCauchyEvaluationData.firstArena k m B

theorem cached_transfer (m points a b B : ℕ) (s t : MachineState) (h : Cached m points a b B s)
    (hi : ∀ i : ℕ,42300 ≤ i → t.indices i=s.indices i) : Cached m points a b B t :=
  ⟨(hi _ (by decide)).trans h.count,(hi _ (by decide)).trans h.nodes,
   (hi _ (by decide)).trans h.left,(hi _ (by decide)).trans h.right,
   (hi _ (by decide)).trans h.arena,(hi _ (by decide)).trans h.zero⟩

theorem cache_values (m points a b B : ℕ) (s : MachineState)
    (h : NLAFFTClientScalarCauchyNumeratorSetup.Inputs m points a b B s) :
    Cached m points a b B (run cacheAssignments s) := by
  constructor <;> simp [run,cacheAssignments,applyAssignment,destination,value,
    h.count,h.nodes,h.left,h.right,h.arena]

theorem node_values (k m points a b B : ℕ) (s : MachineState) (h : Cached m points a b B s)
    (hC : s.indices 3114=capacity m) (hD : s.indices 3115=denominatorSource k m B)
    (hN : s.indices 3116=numeratorSource k m B) (hE : s.indices 3120=nodeBase k m B) :
    Geometry k m points a b B (run (nodeAssignments k) s) ∧
      (run (nodeAssignments k) s).indices 0=samples m ∧
      (run (nodeAssignments k) s).indices 16=nodeBase k m B := by
  constructor
  · constructor
    · constructor <;> simp [run,nodeAssignments,applyAssignment,destination,value,
        h.count,h.nodes,h.left,h.right,h.arena,h.zero]
    all_goals simp [run,nodeAssignments,applyAssignment,destination,value,
      h.count,h.zero,hC,hD,hN,hE,samples,firstArena]
  · simp [run,nodeAssignments,applyAssignment,destination,value,h.count,h.zero,hE,samples]

theorem numerator_values (k m points a b B : ℕ) (s : MachineState) (h : Geometry k m points a b B s) :
    (run numeratorAssignments s).indices 0=capacity m ∧
    (run numeratorAssignments s).indices 1=samples m ∧
    (run numeratorAssignments s).indices 15=numeratorSource k m B ∧
    (run numeratorAssignments s).indices 16=nodeBase k m B ∧
    (run numeratorAssignments s).indices 17=firstArena k m B := by
  simp [run,numeratorAssignments,applyAssignment,destination,value,h.zero,
    h.capacity,h.samples,h.numerator,h.nodeBase,h.firstArena]

end NLAFFTClientScalarCauchyEvaluationMetadata
