module

public import SpectralRegularisation.Implementation.StructuredInverseDFSPreparedNodeWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSChildCopyProgram
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSPreparationModel
  NLAStructuredInverseDFSGatherCall

def rows (n w : ℕ) (step : Fin 4) : ℕ := if step.val=2 then w else n

def cols (n w : ℕ) (step : Fin 4) : ℕ := if step.val=1 then w else if step.val=3 then 1 else n

def sourceIndex (second : Bool) (step : Fin 4) : ℕ :=
  if second then [6044,6039,6040,6048].getD step.val 0 else [6030,6026,6034,6028].getD step.val 0

def destinationIndex (step : Fin 4) : ℕ := [6046,6049,6050,6051].getD step.val 0

def source (N n w base : ℕ) (second : Bool) (step : Fin 4) : ℕ :=
  if second then [NLAStructuredInverseSchurProgram.schurBase (firstData N n w base),
    NLAStructuredInverseSchurProgram.schurU (firstData N n w base),
    NLAStructuredInverseSchurProgram.schurV (firstData N n w base),inputNodes N w base+2*n].getD step.val 0
  else [principal N n w base,inputU N w base,leftV N n w base,inputNodes N w base].getD step.val 0

def target (N n w base : ℕ) (step : Fin 4) : ℕ :=
  [NLAStructuredInverseDFSLayout.childBase N n w base,inputU n w (NLAStructuredInverseDFSLayout.childBase N n w base),inputV n w (NLAStructuredInverseDFSLayout.childBase N n w base),
    inputNodes n w (NLAStructuredInverseDFSLayout.childBase N n w base)].getD step.val 0

def columnArgument (step : Fin 4) : Assignment :=
  if step.val=3 then .literal 1401 1 else .add 1401 (if step.val=1 then 6004 else 6002) 6010

def arguments (second : Bool) (step : Fin 4) : List Assignment := [
  .add 1400 (if step.val=2 then 6004 else 6002) 6010,columnArgument step,.add 1402 1401 6010,
  .add 1403 (sourceIndex second step) 6010,.add 1404 (destinationIndex step) 6010]

def stepSources (second : Bool) (step : Fin 4) : List Program :=
  [program (arguments second step),NLARectangularCropRows.cropProgram]

def steps : List (Fin 4) := [0,1,2,3]

def sources (second : Bool) : List Program := steps.flatMap (stepSources second)

def stepClock (n w : ℕ) (step : Fin 4) : ℕ := rows n w step*(12*cols n w step+13)+16

def copyClock (n w : ℕ) : ℕ := 12*n*n+24*n*w+51*n+13*w+64

theorem source_index (N n w base : ℕ) (second : Bool) (step : Fin 4) (s : MachineState)
    (h : CacheValues N n w base s) : s.indices (sourceIndex second step)=source N n w base second step := by
  exact h (sourceIndex second step,source N n w base second step) (by
    cases second <;> fin_cases step <;> simp [cachePairs,sourceIndex,source])

theorem target_index (N n w base : ℕ) (step : Fin 4) (s : MachineState)
    (h : CacheValues N n w base s) : s.indices (destinationIndex step)=target N n w base step := by
  exact h (destinationIndex step,target N n w base step) (by
    fin_cases step <;> simp [cachePairs,destinationIndex,target])

theorem arguments_values (N n w base : ℕ) (second : Bool) (step : Fin 4) (s : MachineState)
    (hCore : CoreInputs N n w base s) (hCache : CacheValues N n w base s) :
    let ready := run (arguments second step) {s with pc:=0}
    ready.indices 1400=rows n w step ∧ ready.indices 1401=cols n w step ∧ ready.indices 1402=cols n w step ∧
      ready.indices 1403=source N n w base second step ∧ ready.indices 1404=target N n w base step := by
  have hSource := source_index N n w base second step s hCache
  have hTarget := target_index N n w base step s hCache
  cases second <;> fin_cases step <;>
    simp_all [arguments,columnArgument,run,applyAssignment,value,destination,rows,cols,sourceIndex,destinationIndex,
      source,target,hCore.half,hCore.width,hCore.zero]

end NLAStructuredInverseDFSChildCopyProgram
