module

public import SpectralRegularisation.Implementation.RootBatchContiguousRowsWork
public import SpectralRegularisation.Implementation.RootBatchBlockCopiesWork
public import SpectralRegularisation.Implementation.RootBatchPhysicalUnitSignsWork

@[expose] public section

/-! A fresh sign arena has two contiguous m-by-n source panels beyond the
translated sign machine's work space.  Panels store raw current row and
column candidates for the flagged labels. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation NLANaturalIndexCode

def leftBase (n m : ℕ) := 10000*(n+1)*(m+1)
def rightBase (n m : ℕ) := leftBase n m+2*n*m

theorem source_bounds (n m : ℕ) : scaledOutputBase m n+2*n≤leftBase n m ∧
    leftBase n m+2*n*m≤rightBase n m := by
  constructor
  · simp [scaledOutputBase,twoPassRightBase,outerSignBase,outerCoefficientBase,leftBase]
    nlinarith only [Nat.zero_le n,Nat.zero_le m,Nat.zero_le (n*m)]
  · rfl

def allocate : List Assignment := [
  .literal 130864 0,.literal 130862 1,.literal 130863 2,.literal 130869 10000,
  .add 130850 0 130864,.add 130851 107700 130864,.add 130852 113611 130864,.add 130853 113612 130864,
  .add 130854 114011 130864,.add 130856 31 130864,.literal 130860 0,.literal 130861 0,
  .add 130870 130850 130862,.add 130871 130851 130862,.mul 130872 130869 130870,
  .mul 130873 130872 130871,.mul 130874 130863 130850,.mul 130875 130874 130851,
  .add 130876 130873 130875,.add 130857 130856 130873,.add 130858 130856 130876,
  .add 130859 130858 130875]

def init (a : MachineState) := run allocate a

structure Setup (a b : MachineState) : Prop where
  nword : b.indices 130850=a.indices 0
  mword : b.indices 130851=a.indices 107700
  lSource : b.indices 130852=a.indices 113611
  rSource : b.indices 130853=a.indices 113612
  scores : b.indices 130854=a.indices 114011
  arena : b.indices 130856=a.indices 31
  lOut : b.indices 130857=a.indices 31+leftBase (a.indices 0) (a.indices 107700)
  rOut : b.indices 130858=a.indices 31+rightBase (a.indices 0) (a.indices 107700)
  frontier : b.indices 130859=a.indices 31+rightBase (a.indices 0) (a.indices 107700)+2*a.indices 0*a.indices 107700
  selected : b.indices 130860=0
  counter : b.indices 130861=0
  one : b.indices 130862=1
  two : b.indices 130863=2
  zero : b.indices 130864=0
  stride : b.indices 130874=2*a.indices 0
  lVirtual : b.indices 130873=leftBase (a.indices 0) (a.indices 107700)
  rVirtual : b.indices 130876=rightBase (a.indices 0) (a.indices 107700)
  memory : b.memory=a.memory
  registers : b.registers=a.registers
  indices : ∀ i,(i<130850 ∨ 130877 ≤ i)→b.indices i=a.indices i

theorem allocation_frame (a : MachineState) (i : ℕ) (h : i<130850 ∨ 130877 ≤ i) :
    (init a).indices i=a.indices i := by
  apply run_index_outside
  intro x hx
  have all : allocate.all (fun q=>decide (130850≤destination q ∧ destination q<130877))=true:=by decide +kernel
  have w:=of_decide_eq_true ((List.all_eq_true.mp all) x hx);omega

theorem allocation (a : MachineState) (pc : a.pc=0) : execute (program allocate) 22 a=some (init a) ∧
    Halted (program allocate) (init a) ∧ Setup a (init a) := by
  obtain ⟨ex,ht,_⟩:=NLANaturalIndexCode.program_correct allocate a pc
  refine ⟨ex,ht,?_⟩
  constructor
  all_goals first | exact run_memory _ _ | exact run_reals _ _ | exact allocation_frame a | skip
  all_goals simp [init,allocate,run,applyAssignment,value,destination,leftBase,rightBase]

end NLARootBatch.Gather
end
