module

/- Attributed higher-client port of ScalarCauchyNumeratorSetupWork; original guarded source
SHA256 740796e9c6e4e3c5821ec6c74c1b7f0fa910746fc3ff440e2a91c4a3ebabfe3a. Actual polynomial
execution is retargeted to the proved quotient-FFT backend and fixed radix32 layout; all
runtime dimensions, input norms, source bounds and output/frame meanings are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientScalarCauchyNumeratorProgramWork
public import SpectralRegularisation.Implementation.PolynomialProductTreeProductWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarCauchyNumeratorSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFFTClientScalarCauchyNumeratorProgram

def treeBase (m B : ℕ) : ℕ := B+2*m

def endAddress (k m B : ℕ) : ℕ := NLAPolynomialProductTreeLayout.levelBase
  (NLAFFTClientPolynomialWeightedTreeInvariant.weightedBase k (treeBase m B) (Nat.clog 2 m))
  (2*(67*k+4)) (Nat.clog 2 m) (Nat.clog 2 m+1)

structure Inputs (m points a b B : ℕ) (s : MachineState) : Prop where
  count : s.indices 42100=m
  nodes : s.indices 42101=points
  left : s.indices 42102=a
  right : s.indices 42103=b
  arena : s.indices 42104=B

def prepared (k block next : ℕ) (args : List Assignment) (s : MachineState) : MachineState :=
  callResult k block next (run args {s with pc:=0})

theorem setup_execution (k b next : ℕ) (args : List Assignment) (hb : b<5)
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
    (hOut : ∀ a∈args,r≠destination a) :
    (prepared k b next args s).indices r=s.indices r := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  exact run_index_outside args {s with pc:=0} r hOut

theorem Inputs.transfer (m points a b B : ℕ) {s t : MachineState} (h : Inputs m points a b B s)
    (hFrame : ∀ r,42100≤r → t.indices r=s.indices r) : Inputs m points a b B t :=
  ⟨(hFrame _ (by decide)).trans h.count,(hFrame _ (by decide)).trans h.nodes,
   (hFrame _ (by decide)).trans h.left,(hFrame _ (by decide)).trans h.right,
   (hFrame _ (by decide)).trans h.arena⟩

theorem endAddress_ge (k m B : ℕ) : treeBase m B≤endAddress k m B := by
  simp only [endAddress,NLAPolynomialProductTreeLayout.levelBase,
    NLAFFTClientPolynomialWeightedTreeInvariant.weightedBase]
  omega

end NLAFFTClientScalarCauchyNumeratorSetup
