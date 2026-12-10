module

public import SpectralRegularisation.Implementation.StructuredInversePaddingRootWork
public import SpectralRegularisation.Implementation.StructuredInverseDFSRootRuntimeWork
public import SpectralRegularisation.Implementation.MatrixRadixPaddingWork
public import SpectralRegularisation.Implementation.UniformGramInverseCropAlgebraWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseArbitraryProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

/-- The seven ordinary input metadata words; no capacity, level, padded array,
allocator address, inverse or successful execution trace is supplied. -/
structure Inputs (n w a u v nodes output : ℕ) (s : MachineState) : Prop where
  order : s.indices 6900=n
  width : s.indices 6901=w
  matrix_eq : s.indices 6902=a
  left_eq : s.indices 6903=u
  right_eq : s.indices 6904=v
  nodes_eq : s.indices 6905=nodes
  output_eq : s.indices 6906=output

/-- A sum of ordinary array endpoints protects every raw input, even when
arrays alias one another. Only the subsequent charged arithmetic uses it. -/
def rawEnd (n w a u v nodes output : ℕ) : ℕ :=
  (a+2*n*n)+(u+2*n*w)+(v+2*w*n)+(nodes+2*n)+(output+2*n*n)

def freshBase (n w level a u v nodes output : ℕ) : ℕ :=
  rawEnd n w a u v nodes output+3*level

def initialArguments : List Assignment := [.literal 6990 0,.add 1004 6900 6990]

/-- Runtime capacity and level are copied from the actual least-power loop.
Every array endpoint and the stack/canonical base is then computed by ordinary
index additions and multiplications. All destinations are fresh SSA slots. -/
def layoutArguments : List Assignment := [
  .add 6910 64 6990,.add 6911 1051 6990,.literal 6940 2,.literal 6941 3,
  .mul 6942 6900 6900,.mul 6943 6942 6940,.mul 6944 6900 6901,.mul 6945 6944 6940,
  .add 6946 6902 6943,.add 6947 6903 6945,.add 6948 6904 6945,
  .mul 6950 6940 6900,.add 6951 6905 6950,.add 6952 6906 6943,
  .add 6953 6946 6947,.add 6954 6948 6951,.add 6955 6953 6954,
  .add 6912 6955 6952,.mul 6956 6941 6911,.add 6913 6912 6956]

def paddingArguments : List Assignment := [
  .add 6700 6900 6990,.add 6701 6910 6990,.add 6702 6901 6990,.add 6703 6902 6990,
  .add 6704 6903 6990,.add 6705 6904 6990,.add 6706 6905 6990,.add 6707 6913 6990]

def rootArguments : List Assignment := [
  .add 6100 6910 6990,.add 6101 6901 6990,.add 6102 6913 6990,.add 6103 6912 6990]

def cropArguments : List Assignment := [
  .add 1400 6900 6990,.add 1401 6900 6990,.add 1402 6910 6990,
  .add 1403 6913 6990,.add 1404 6906 6990]

def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program := [
  program initialArguments,NLAMatrixRadixPadding.paddingProgram 2,program layoutArguments,
  program paddingArguments,NLAStructuredInversePaddingProgram.paddingProgram,
  program rootArguments,NLAStructuredInverseDFSRootProgram.rootProgram scheme,
  program cropArguments,NLARectangularCropRows.cropProgram]

def rootProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (programSize (sources scheme))++[.halt]

def clock (q R n w : ℕ) : ℕ :=
  3*Nat.clog 2 n+5+NLAStructuredInversePaddingProgram.clock n (2^Nat.clog 2 n) w+
  NLAStructuredInverseDFSRootProgram.rootClock q R (Nat.clog 2 n) w+n*(12*n+13)+9+48

structure Caches (n N w level a u v nodes output : ℕ) (s : MachineState) : Prop extends Inputs n w a u v nodes output s where
  capacity : s.indices 6910=N
  height : s.indices 6911=level
  cursor : s.indices 6912=rawEnd n w a u v nodes output
  base_eq : s.indices 6913=freshBase n w level a u v nodes output
  zero : s.indices 6990=0

theorem layout_safe : NLANaturalIndexSSA.Safe layoutArguments := by decide

theorem rawEnd_covers (n w a u v nodes output : ℕ) :
    a+2*n*n ≤ rawEnd n w a u v nodes output ∧
    u+2*n*w ≤ rawEnd n w a u v nodes output ∧
    v+2*w*n ≤ rawEnd n w a u v nodes output ∧
    nodes+2*n ≤ rawEnd n w a u v nodes output ∧
    output+2*n*n ≤ rawEnd n w a u v nodes output := by
  dsimp [rawEnd]
  omega

end NLAStructuredInverseArbitraryProgram
