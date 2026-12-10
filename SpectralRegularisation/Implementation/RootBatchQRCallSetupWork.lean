module

public import SpectralRegularisation.Implementation.RootBatchQRPhysicalProductWork
public import SpectralRegularisation.Implementation.RootBatchSceneAfterThinWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLANodewiseQuotient NLARealRegisterFrames
def qrMatrixPort (adj : Bool) (offset : ℕ) := if adj then 178140+offset else 178130+offset
def qrSetupArgs (adj : Bool) : List Assignment :=[
  .literal 178099 0,.literal 132704 2,.literal 132752 0,.literal 132758 1,
  .add 132700 (if adj then 178100 else 178101) 178099,.add 132701 (if adj then 178101 else 178100) 178099,
  .add 132702 178102 178099,.add 132707 (qrMatrixPort adj 0) 178099,.add 132708 (qrMatrixPort adj 1) 178099,
  .add 132709 (qrMatrixPort adj 2) 178099,.add 132710 (qrMatrixPort adj 3) 178099,
  .add 132711 178120 178099,.add 132712 178120 132758]
def qrSetupReals (adj : Bool) : Program :=[.copy 132730 178100 1,.copy 132731 178101 2,.copy 132732 178102 3,
  .copy 132733 (qrMatrixPort adj 4) 4,.literal 132799 1 5,.halt]
def qrSetup (adj : Bool):=sequenceProgram (program (qrSetupArgs adj)) (qrSetupReals adj)
def qrSetupImage (a : MachineState) (adj : Bool):MachineState:=
  let c:=run (qrSetupArgs adj) a
  {c with pc:=0,registers:=Function.update (Function.update (Function.update (Function.update (Function.update a.registers
    132730 (a.registers 178100)) 132731 (a.registers 178101)) 132732 (a.registers 178102))
    132733 (a.registers (qrMatrixPort adj 4))) 132799 1}
theorem qr_setup (adj : Bool) (a : MachineState) (pc : a.pc=0) :
    ∃ f,execute (qrSetup adj) 19 a=some f ∧ Halted (qrSetup adj) f ∧ {f with pc:=0}=qrSetupImage a adj:=by
  obtain ⟨go,h,_⟩:=program_correct (qrSetupArgs adj) a pc
  let c:={run (qrSetupArgs adj) a with pc:=0}
  let r:={qrSetupImage a adj with pc:=5}
  have re : c.registers=a.registers:=run_reals _ _
  have ex : execute (qrSetupReals adj) 5 c=some r:=by
    cases adj <;> simp [execute,step,qrSetupReals,r,qrSetupImage,c,run_reals,qrMatrixPort]
  have hh : Halted (qrSetupReals adj) r:=by rfl
  exact ⟨_,execute_sequence _ _ _ _ _ _ _ go h ex,halted_sequence _ _ _ hh,rfl⟩
structure QRTableSource (a : MachineState) (adj : Bool) (N j b : ℕ) (mat : Bool→ℕ→ℕ→ℝ) : Prop where
  dim : a.indices 178100=N
  rank : a.indices 178101=j
  small : j≤N
  positive : 1≤N
  budget : (2*N)^4≤2^b
  bits : a.indices 178102=26*(8*b)
  mesh : a.registers 178100=groupMesh (8*b)
  shift : a.registers 178101=(groupMantissa (8*b):ℝ)
  radix : a.registers 178102=((2^(26*(8*b)):ℕ):ℝ)
  power : a.registers (qrMatrixPort adj 4)=((2^(26*(8*b)):ℕ):ℝ)^(if adj then j else N)
  entries : ∀ p i,i<(if adj then j else N) → ∀ k,k<(if adj then N else j) → |mat p i k|≤1
  cols : ∀ p : Bool,a.indices (qrMatrixPort adj (if p then 1 else 0))+(if adj then N else j)≤a.indices 31
  biases : ∀ p : Bool,a.indices (qrMatrixPort adj (if p then 3 else 2))+(if adj then j else N)≤a.indices 31
  stored : ∀ p : Bool,Resident (26*(8*b)) (if adj then j else N) (if adj then N else j) (groupMantissa (8*b):ℤ)
    (fun i k=>meshInt (mat p i k) (groupMesh (8*b))) (a.indices (qrMatrixPort adj (if p then 1 else 0)))
    (a.indices (qrMatrixPort adj (if p then 3 else 2))) a.memory
end NLARootBatch.Packed
end
