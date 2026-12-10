module

/- Attributed source port of BatchedCoreTwoProductDataWork; original pinned source SHA256 a87a807560c84d64a774fb87a2894c080b2dc33403dc985d14a61577f5157577. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreTwoProductProgramWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreTwoProductData
open DeterministicSpectralRegularisation

structure Layout where
  order : ℕ
  alpha : ℕ
  beta : ℕ
  channels : ℕ
  halfPrecision : ℕ
  weightCount : ℕ
  outputCount : ℕ
  shift : ℕ
  mode : ℕ
  weights : ℕ
  left : ℕ
  right : ℕ
  output : ℕ
  buffer : ℕ
  arena : ℕ

def chunks (L : Layout) : ℕ := NLAThinProductBlocking.blockCount L.weightCount L.halfPrecision
def twicePrecision (L : Layout) : ℕ := 2*L.halfPrecision
def triplePrecision (L : Layout) : ℕ := 3*L.halfPrecision
def weightBase (L : Layout) : ℕ := L.buffer
def leftBase (L : Layout) : ℕ := weightBase L+2*(chunks L*L.alpha*L.halfPrecision)
def rightBase (L : Layout) : ℕ := leftBase L+2*(L.alpha*L.channels*L.halfPrecision)
def firstBase (L : Layout) : ℕ := rightBase L+2*((L.channels*L.beta)*twicePrecision L)
def secondBase (L : Layout) : ℕ := firstBase L+2*((chunks L*L.channels+L.alpha*L.beta)*twicePrecision L)
def bufferEnd (L : Layout) : ℕ := secondBase L+2*((chunks L*L.beta)*triplePrecision L)
def rightCount (L : Layout) : ℕ := if L.mode=0 then twicePrecision L else L.halfPrecision
def firstRows (L : Layout) : ℕ := if L.mode=0 then chunks L else L.alpha
def firstInner (L : Layout) : ℕ := if L.mode=0 then L.alpha else L.channels
def firstCols (L : Layout) : ℕ := if L.mode=0 then L.channels else L.beta
def firstKeep (L : Layout) : ℕ := if L.mode=0 then twicePrecision L else L.halfPrecision
def secondCount (L : Layout) : ℕ := if L.mode=0 then twicePrecision L else L.halfPrecision
def secondKeep (L : Layout) : ℕ := if L.mode=0 then triplePrecision L else twicePrecision L
def firstLeft (L : Layout) : ℕ := if L.mode=0 then weightBase L else leftBase L
def firstRight (L : Layout) : ℕ := if L.mode=0 then leftBase L else rightBase L
def secondLeft (L : Layout) : ℕ := if L.mode=0 then firstBase L else weightBase L
def secondRight (L : Layout) : ℕ := if L.mode=0 then rightBase L else firstBase L
def secondInner (L : Layout) : ℕ := if L.mode=0 then L.channels else L.alpha

def weightLayout (L : Layout) : NLABatchedPolynomialWindowData.Layout :=
  {outRows:=chunks L,sourceRows:=chunks L,sourceCols:=L.alpha,
    sourceCount:=L.halfPrecision,outCount:=L.halfPrecision,rowStart:=0,colStart:=0,
    rowStride:=L.halfPrecision,colStride:=L.weightCount,rowCap:=L.weightCount,
    outCols:=L.alpha,shift:=0,source:=L.weights,output:=weightBase L}

def leftLayout (L : Layout) : NLABatchedPolynomialWindowData.Layout :=
  {outRows:=L.alpha,sourceRows:=L.alpha,sourceCols:=L.channels,
    sourceCount:=L.halfPrecision,outCount:=L.halfPrecision,rowStart:=0,colStart:=0,
    rowStride:=L.channels*twicePrecision L,colStride:=twicePrecision L,
    rowCap:=L.alpha*(L.channels*twicePrecision L),outCols:=L.channels,
    shift:=0,source:=L.left,output:=leftBase L}

def rightLayout (L : Layout) : NLABatchedPolynomialWindowData.Layout :=
  {outRows:=L.channels,sourceRows:=L.channels,sourceCols:=L.beta,
    sourceCount:=L.halfPrecision,outCount:=rightCount L,rowStart:=0,colStart:=0,
    rowStride:=twicePrecision L,colStride:=L.channels*twicePrecision L,
    rowCap:=L.channels*twicePrecision L,outCols:=L.beta,
    shift:=0,source:=L.right,output:=rightBase L}

def firstLayout (L : Layout) : NLAFFTClientPolynomialTallSkinnyData.Layout :=
  {order:=L.order,rows:=firstRows L,inner:=firstInner L,cols:=firstCols L,
    inputCount:=L.halfPrecision,keep:=firstKeep L,left:=firstLeft L,right:=firstRight L,
    output:=firstBase L,arena:=L.arena}

def secondLayout (L : Layout) : NLAFFTClientPolynomialTallSkinnyData.Layout :=
  {order:=L.order,rows:=chunks L,inner:=secondInner L,cols:=L.beta,
    inputCount:=secondCount L,keep:=secondKeep L,left:=secondLeft L,right:=secondRight L,
    output:=secondBase L,arena:=L.arena}

def joinLayout (L : Layout) : NLABatchedPolynomialJoinData.Layout :=
  {rows:=chunks L,cols:=L.beta,inputCount:=secondKeep L,outputCount:=L.outputCount,
    step:=L.halfPrecision,shift:=L.shift,source:=secondBase L,output:=L.output}

structure Inputs (L : Layout) (s : MachineState) : Prop where
  order_eq : s.indices 0=L.order
  alpha_eq : s.indices 1=L.alpha
  beta_eq : s.indices 2=L.beta
  channels_eq : s.indices 3=L.channels
  precision_eq : s.indices 4=L.halfPrecision
  weightCount_eq : s.indices 5=L.weightCount
  outputCount_eq : s.indices 6=L.outputCount
  shift_eq : s.indices 7=L.shift
  mode_eq : s.indices 8=L.mode
  weights_eq : s.indices 15=L.weights
  left_eq : s.indices 16=L.left
  right_eq : s.indices 17=L.right
  output_eq : s.indices 18=L.output
  buffer_eq : s.indices 19=L.buffer
  arena_eq : s.indices 20=L.arena

theorem right_count_bounds (L : Layout) :
    L.halfPrecision ≤ rightCount L ∧ rightCount L ≤ twicePrecision L := by
  by_cases h : L.mode=0 <;> simp [rightCount,twicePrecision,h] <;> omega

theorem first_capacity (L : Layout) :
    firstRows L*firstCols L*firstKeep L ≤
      (chunks L*L.channels+L.alpha*L.beta)*twicePrecision L := by
  by_cases h : L.mode=0
  · simp only [firstRows,firstCols,firstKeep,if_pos h,twicePrecision]
    nlinarith only [Nat.zero_le (L.alpha*L.beta*L.halfPrecision)]
  · simp only [firstRows,firstCols,firstKeep,if_neg h,twicePrecision]
    nlinarith only [Nat.zero_le (chunks L*L.channels*L.halfPrecision),
      Nat.zero_le (L.alpha*L.beta*L.halfPrecision)]

theorem second_capacity (L : Layout) :
    chunks L*L.beta*secondKeep L ≤ chunks L*L.beta*triplePrecision L := by
  by_cases h : L.mode=0
  · simp only [secondKeep,if_pos h]
    exact le_rfl
  · simp only [secondKeep,if_neg h,twicePrecision,triplePrecision]
    nlinarith only [Nat.zero_le (chunks L*L.beta*L.halfPrecision)]

theorem source_before_join (L : Layout) (hBefore : bufferEnd L ≤ L.output) :
    (joinLayout L).source+NLABatchedPolynomialJoinData.inputWords (joinLayout L) ≤ (joinLayout L).output := by
  have hCap:=second_capacity L
  dsimp only [joinLayout,NLABatchedPolynomialJoinData.inputWords,
    NLABatchedPolynomialJoinData.inputCoefficients,NLABatchedPolynomialJoinData.inputCells]
  dsimp only [bufferEnd] at hBefore
  nlinarith only [hCap,hBefore]

end NLAFFTClientBatchedCoreTwoProductData

