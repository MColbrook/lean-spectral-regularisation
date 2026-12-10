module

public import SpectralRegularisation.Implementation.StructuredInverseDFSGatherCallWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSLayoutProgramWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSGatherProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram

def blockDestination (N n w base : ℕ) (row column : Fin 2) : ℕ :=
  if row.val=0 then (if column.val=0 then principal N n w base else upper N n w base)
  else (if column.val=0 then lower N n w base else lowerRight N n w base)

def squareArguments (row column : Fin 2) : List Assignment := [
  .literal 6054 row.val,.mul 6055 6054 6002,.mul 6056 6055 6000,
  .literal 6057 column.val,.mul 6058 6057 6002,.add 6059 6056 6058,.mul 6064 6059 6012,
  .add 1400 6002 6010,.add 1401 6002 6010,.add 1402 6000 6010,
  .add 1403 6003 6064,.add 1404 (6030+2*row.val+column.val) 6010]

def vectorArguments (column : Fin 2) : List Assignment := [
  .literal 6054 column.val,.mul 6055 6054 6024,
  .add 1400 6004 6010,.add 1401 6002 6010,.add 1402 6000 6010,
  .add 1403 6027 6055,.add 1404 (6034+column.val) 6010]

def squareSources (row column : Fin 2) : List Program :=
  [program (squareArguments row column),NLARectangularCropRows.cropProgram]
def vectorSources (column : Fin 2) : List Program :=
  [program (vectorArguments column),NLARectangularCropRows.cropProgram]
def sources : List Program := squareSources 0 0++squareSources 0 1++squareSources 1 0++squareSources 1 1++
  vectorSources 0++vectorSources 1

theorem cache_bounds (N n w base : ℕ) : ∀ pair ∈ cachePairs N n w base, 6020 ≤ pair.1 ∧ pair.1 ≤ 6052 := by
  simp [cachePairs]

theorem CacheValues.transfer (N n w base : ℕ) {s t : MachineState} (h : CacheValues N n w base s)
    (hi : ∀ i, 6000 ≤ i → i ≤ 6052 → t.indices i = s.indices i) : CacheValues N n w base t := by
  intro pair hp
  have hBounds := cache_bounds N n w base pair hp
  exact (hi pair.1 (by omega) hBounds.2).trans (h pair hp)

theorem square_arguments_values (N n w base : ℕ) (row column : Fin 2) (s : MachineState)
    (hN : s.indices 6000 = N) (hn : s.indices 6002 = n) (hBase : s.indices 6003 = base)
    (hZero : s.indices 6010 = 0) (hTwo : s.indices 6012 = 2) (h : CacheValues N n w base s) :
    let ready := run (squareArguments row column) {s with pc := 0}
    ready.indices 1400 = n ∧ ready.indices 1401 = n ∧ ready.indices 1402 = N ∧
      ready.indices 1403 = base+2*(row.val*n*N+column.val*n) ∧
      ready.indices 1404 = blockDestination N n w base row column := by
  have h0 := h (6030,principal N n w base) (by simp [cachePairs])
  have h1 := h (6031,upper N n w base) (by simp [cachePairs])
  have h2 := h (6032,lower N n w base) (by simp [cachePairs])
  have h3 := h (6033,lowerRight N n w base) (by simp [cachePairs])
  fin_cases row <;> fin_cases column <;>
    simp [squareArguments,run,applyAssignment,value,destination,hN,hn,hBase,hZero,hTwo,h0,h1,h2,h3,
      blockDestination,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] <;> ring

theorem vector_arguments_values (N n w base : ℕ) (column : Fin 2) (s : MachineState)
    (hN : s.indices 6000 = N) (hn : s.indices 6002 = n) (hw : s.indices 6004 = w)
    (hZero : s.indices 6010 = 0) (h : CacheValues N n w base s) :
    let ready := run (vectorArguments column) {s with pc := 0}
    ready.indices 1400 = w ∧ ready.indices 1401 = n ∧ ready.indices 1402 = N ∧
      ready.indices 1403 = inputV N w base+2*column.val*n ∧
      ready.indices 1404 = (if column.val=0 then leftV N n w base else rightV N n w base) := by
  have hCount := h (6024,2*n) (by simp [cachePairs])
  have hSource := h (6027,inputV N w base) (by simp [cachePairs])
  have h0 := h (6034,leftV N n w base) (by simp [cachePairs])
  have h1 := h (6035,rightV N n w base) (by simp [cachePairs])
  fin_cases column <;> simp [vectorArguments,run,applyAssignment,value,destination,hN,hn,hw,hZero,
    hCount,hSource,h0,h1,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

end NLAStructuredInverseDFSGatherProgram
