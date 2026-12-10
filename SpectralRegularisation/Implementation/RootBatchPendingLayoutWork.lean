module

public import SpectralRegularisation.Implementation.RootBatchBlockCopiesWork

@[expose] public section

/-! A pending update occupies two complex-scalar words, the two complex
reference-coordinate vectors and the two real nominal sign vectors.
No dense matrix is rebuilt at insertion. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log
open DeterministicSpectralRegularisation NLANaturalIndexCode

def recordBase (n base k : ℕ) := base+(6*n+2)*k

def allocate : List Assignment := [
  .literal 130809 0,.literal 130811 1,.literal 130812 2,.literal 130813 6,
  .mul 130815 130812 130800,.mul 130816 130813 130800,.add 130817 130816 130812,
  .mul 130818 130817 130802,.add 130819 130801 130818,.add 130820 130819 130811,
  .add 130821 130819 130812,.add 130822 130821 130815,.add 130823 130822 130815,
  .add 130824 130823 130800,.add 130827 31 130809,.add 130828 15 130809,.add 130829 16 130809]

def aPort : Copy.Ports:=⟨130815,130803,130821,by decide,by decide,by decide⟩
def bPort : Copy.Ports:=⟨130815,130804,130822,by decide,by decide,by decide⟩
def uPort : Copy.Ports:=⟨130800,130805,130823,by decide,by decide,by decide⟩
def vPort : Copy.Ports:=⟨130800,130806,130824,by decide,by decide,by decide⟩
def fields := [aPort,bPort,uPort,vPort]

structure Layout (n base k : ℕ) (a b : MachineState) : Prop where
  nword : b.indices 130800=n
  index : b.indices 130802=k
  double : b.indices 130815=2*n
  scalar : b.indices 130819=recordBase n base k
  imag : b.indices 130820=recordBase n base k+1
  actualA : b.indices 130821=recordBase n base k+2
  actualB : b.indices 130822=recordBase n base k+2+2*n
  nominalU : b.indices 130823=recordBase n base k+2+4*n
  nominalV : b.indices 130824=recordBase n base k+2+5*n
  src : ∀ i,130803 ≤ i→i≤130806→b.indices i=a.indices i
  baseFrame : b.indices 130801=a.indices 130801
  zero : b.indices 130809=0
  one : b.indices 130811=1
  oldFrontier : b.indices 130827=a.indices 31
  oldLeft : b.indices 130828=a.indices 15
  oldRight : b.indices 130829=a.indices 16
  other : ∀ i,(i<130809 ∨ 130830 ≤ i)→ b.indices i=a.indices i

theorem alloc_frame (a : MachineState) (i : ℕ) (h : i<130809 ∨ 130830 ≤ i) :
    (run allocate a).indices i=a.indices i := by
  apply run_index_outside
  intro x hx
  have all : allocate.all (fun q=>decide (130809≤destination q ∧ destination q<130830))=true:=by decide +kernel
  have hh:=of_decide_eq_true ((List.all_eq_true.mp all) x hx)
  omega

theorem alloc_correct (a : MachineState) (pc : a.pc=0) :
    execute (program allocate) 17 a=some (run allocate a) ∧ Halted (program allocate) (run allocate a) ∧
      Layout (a.indices 130800) (a.indices 130801) (a.indices 130802) a (run allocate a) ∧
      (run allocate a).memory=a.memory ∧ (run allocate a).registers=a.registers := by
  obtain ⟨ex,ht,_⟩:=NLANaturalIndexCode.program_correct allocate a pc
  refine ⟨ex,ht,?_,run_memory _ _,run_reals _ _⟩
  constructor
  all_goals first | exact alloc_frame a _ (Or.inl (by decide)) | exact alloc_frame a | skip
  case src=>intro i h1 h2;exact alloc_frame a i (Or.inl (by omega))
  all_goals simp [allocate,run,applyAssignment,value,destination,recordBase] <;> omega

def scalarCode : Program := [.write 130819 4 1,.write 130820 5 2,.halt]

def scalarState (s : MachineState) : MachineState :=
  {s with
    pc:=2
    memory:=Function.update (Function.update s.memory (s.indices 130819) (s.registers 4))
      (s.indices 130820) (s.registers 5)}

theorem scalar_write (s : MachineState) (pc : s.pc=0) :
    execute scalarCode 2 s=some (scalarState s) ∧ Halted scalarCode (scalarState s) := by
  constructor
  · simp [execute,step,scalarCode,scalarState,pc]
  · rfl

def publish : List Assignment := [
  .add 130802 130802 130811,.add 0 130800 130809,.add 31 130827 130809,
  .add 15 130828 130809,.add 16 130829 130809]

end NLARootBatch.Log
end
