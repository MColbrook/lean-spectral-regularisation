module

public import SpectralRegularisation.Implementation.RootBatchQuantizedPackedTableWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def planeColumn (p : Bool) : ℕ:=if p then 132871 else 132870
def planeBias (p : Bool) : ℕ:=if p then 132873 else 132872
def complexPlane (p : Bool) (z : ℂ) :=if p then z.im else z.re

def setupPlane (imag : Bool) : List Assignment := [.literal 132600 0,.literal 132601 1,.literal 131072 2,
  .mul 131070 132852 132853,.add 131071 132854 (if imag then 132601 else 132600),
  .add 131073 31 132600,.literal 131074 0,.add 131012 132702 132600,.literal 131045 0,
  .add 131040 132852 132600,.add 131041 132853 132600,.add 131042 31 132600,
  .add 131043 31 131070,.add 131044 131043 132852,.add (planeColumn imag) 131044 132600,
  .add (planeBias imag) 131043 132600,.add 31 131044 132853]
def loadPlane : Program := [.copy 131027 132730 1,.copy 131028 132731 2,.copy 131029 132732 3,
  .copy 131042 132731 4,.copy 131041 132732 5,.halt]
def planeWords (a : MachineState) : MachineState :=
  {a with pc:=5,registers:=Function.update (Function.update (Function.update (Function.update (Function.update
    a.registers 131027 (a.registers 132730)) 131028 (a.registers 132731)) 131029 (a.registers 132732))
    131042 (a.registers 132731)) 131041 (a.registers 132732)}
def planeHeader (p : Bool) :=sequenceProgram (program (setupPlane p)) loadPlane
def planeReady (s : MachineState) (p : Bool) :=relocateState (program (setupPlane p)).length (planeWords {run (setupPlane p) s with pc:=0})
def buildPlane (p : Bool) :=sequenceProgram (planeHeader p) quantizedTable

theorem plane_header (a : MachineState) (p : Bool) (pc : a.pc=0) :
    execute (planeHeader p) 23 a=some (planeReady a p) ∧ Halted (planeHeader p) (planeReady a p) := by
  obtain ⟨ex,hh,_⟩:=program_correct (setupPlane p) a pc
  let c:={run (setupPlane p) a with pc:=0}
  have run : execute loadPlane 5 c=some (planeWords c):=by simp [execute,step,loadPlane,planeWords,c]
  have stop : Halted loadPlane (planeWords c):=rfl
  exact ⟨execute_sequence _ _ _ _ _ _ _ ex hh run,halted_sequence _ _ _ stop⟩

structure PlaneShape (a f : MachineState) (p : Bool) : Prop where
  count : f.indices 131070=a.indices 132852*a.indices 132853
  raw : f.indices 131071=a.indices 132854+(if p then 1 else 0)
  stride : f.indices 131072=2
  fresh : f.indices 131073=a.indices 31
  zero : f.indices 131074=0
  bits : f.indices 131012=a.indices 132702
  first : f.indices 131045=0
  rows : f.indices 131040=a.indices 132852
  width : f.indices 131041=a.indices 132853
  source : f.indices 131042=f.indices 131073
  bias : f.indices 131043=f.indices 131073+a.indices 132852*a.indices 132853
  cols : f.indices 131044=f.indices 131043+a.indices 132852
  pubCol : f.indices (planeColumn p)=f.indices 131044
  pubBias : f.indices (planeBias p)=f.indices 131043
  frontier : f.indices 31=f.indices 131044+a.indices 132853
  mesh : f.registers 131027=a.registers 132730
  shift : f.registers 131028=a.registers 132731
  radix : f.registers 131029=a.registers 132732
  digit : f.registers 131042=a.registers 132731
  power : f.registers 131041=a.registers 132732
  mem : f.memory=a.memory

theorem plane_shape (a : MachineState) (p : Bool) : PlaneShape a (planeReady a p) p := by
  cases p <;> constructor <;> simp [planeReady,relocateState,planeWords,setupPlane,planeColumn,planeBias,run,applyAssignment,destination,value]

theorem plane_read {a c : MachineState} {p : Bool} (cfg : PlaneShape a c p) (k : ℕ) :
    QuantArray.atWord c k=complexPlane p (NLAPolynomialDegree.readComplex a.memory (a.indices 132854) k) := by
  unfold QuantArray.atWord
  rw [cfg.raw,cfg.stride,cfg.mem];cases p <;> simp [complexPlane,NLAPolynomialDegree.readComplex] <;> congr 1 <;> omega

theorem table_index_frames {a f : MachineState} {t : ℕ} (ex : execute quantizedTable t a=some f) :
    f.indices 31=a.indices 31 ∧ ∀ k,132700≤k → f.indices k=a.indices k := by
  constructor
  · apply execute_keeps_index _ _ _ _ _ _ ex;unfold programKeepsIndex;decide +kernel
  · apply execute_keeps_large_indices _ _ _ _ _ _ ex;unfold programIndexWritesBelow;decide +kernel
end NLARootBatch.Packed
end
