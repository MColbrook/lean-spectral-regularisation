module

/- Attributed actual arbitrary-query cofactor consumer port of
ScalarCauchyQueryMetadataWork; original source SHA256
7063456c2f3d7b7cea264f587151fba89554fae85114c8b262b3137144eac2c6. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyQueryDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyQueryMetadata
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientScalarCauchyQueryProgram NLAFFTClientScalarCauchyQueryData
open NLAPolynomialProductTreeLayout NLAFFTClientPolynomialWeightedTreeInvariant NLAFFTClientScalarCauchyNumeratorSetup

def denominatorSource (k m B : ℕ) : ℕ :=
  levelBase (treeBase m B) (67*k+4) (Nat.clog 2 m) (Nat.clog 2 m)

def numeratorSource (k m B : ℕ) : ℕ :=
  levelBase (weightedBase k (treeBase m B) (Nat.clog 2 m))
    (2*(67*k+4)) (Nat.clog 2 m) (Nat.clog 2 m)

def prepared (k b next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
  callResult k b next (run args {s with pc:=0})

theorem setup_execution (k b next : ℕ) (args : List Assignment) (hb : b<10)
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

structure Cached (m r points a b queries B : ℕ) (s : MachineState) : Prop where
  count : s.indices 42300=m
  nodes : s.indices 42301=points
  left : s.indices 42302=a
  right : s.indices 42303=b
  arena : s.indices 42304=B
  queryCount : s.indices 42305=r
  querySource : s.indices 42306=queries
  zero : s.indices 42320=0

structure Geometry (k m r points a b queries B : ℕ) (s : MachineState) : Prop extends Cached m r points a b queries B s where
  one : s.indices 42321=1
  two : s.indices 42322=2
  factor : s.indices 42323=134*k+24
  capacity : s.indices 42310=NLAFFTClientScalarCauchyQueryData.capacity m
  denominator : s.indices 42311=denominatorSource k m B
  numerator : s.indices 42312=numeratorSource k m B
  nodeBase : s.indices 42313=queries
  samples : s.indices 42314=r
  firstArena : s.indices 42316=NLAFFTClientScalarCauchyQueryData.firstArena k m B

theorem cached_transfer (m r points a b queries B : ℕ) (s t : MachineState) (h : Cached m r points a b queries B s)
    (hi : ∀ i : ℕ,42300 ≤ i → t.indices i=s.indices i) : Cached m r points a b queries B t :=
  ⟨(hi _ (by decide)).trans h.count,(hi _ (by decide)).trans h.nodes,
   (hi _ (by decide)).trans h.left,(hi _ (by decide)).trans h.right,
   (hi _ (by decide)).trans h.arena,(hi _ (by decide)).trans h.queryCount,
   (hi _ (by decide)).trans h.querySource,(hi _ (by decide)).trans h.zero⟩

theorem cache_values (m r points a b queries B : ℕ) (s : MachineState)
    (h : NLAFFTClientScalarCauchyNumeratorSetup.Inputs m points a b B s)
    (hR : s.indices 42105=r) (hQueries : s.indices 42106=queries) :
    Cached m r points a b queries B (run cacheAssignments s) := by
  constructor <;> simp [run,cacheAssignments,applyAssignment,destination,value,
    h.count,h.nodes,h.left,h.right,h.arena,hR,hQueries]

theorem first_values (k m r points a b queries B : ℕ) (s : MachineState)
    (h : Cached m r points a b queries B s)
    (hC : s.indices 3114=capacity m) (hD : s.indices 3115=denominatorSource k m B)
    (hN : s.indices 3116=numeratorSource k m B) (hE : s.indices 3120=firstArena k m B) :
    Geometry k m r points a b queries B (run (firstAssignments k) s) ∧
      (run (firstAssignments k) s).indices 0=capacity m ∧
      (run (firstAssignments k) s).indices 1=r ∧
      (run (firstAssignments k) s).indices 15=numeratorSource k m B ∧
      (run (firstAssignments k) s).indices 16=queries ∧
      (run (firstAssignments k) s).indices 17=firstArena k m B := by
  constructor
  · constructor
    · constructor <;> simp [run,firstAssignments,applyAssignment,destination,value,
        h.count,h.nodes,h.left,h.right,h.arena,h.queryCount,h.querySource,h.zero]
    all_goals simp [run,firstAssignments,applyAssignment,destination,value,
      h.count,h.queryCount,h.querySource,h.zero,hC,hD,hN,hE]
  · simp [run,firstAssignments,applyAssignment,destination,value,
      h.queryCount,h.querySource,h.zero,hC,hD,hN,hE]

end NLAFFTClientScalarCauchyQueryMetadata
