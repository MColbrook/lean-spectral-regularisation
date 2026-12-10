module

public import SpectralRegularisation.Implementation.RectangularTransposeRootWork
public import SpectralRegularisation.Implementation.DenseSkinnyCallerWork

@[expose] public section

noncomputable section
namespace NLASkinnyDenseProgram
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

/-! The reverse product is (Aᴴ Bᴴ)ᴴ. All three transposes and the complete
dense-by-skinny backend are actual fixed programs. The auxiliary arrays start
after the original inputs/output, permitting aliases at the public boundary. -/

def freshBase (n w a b output : ℕ) : ℕ := a+b+output+2*n*n+4*n*w
def rightBase (n w a b output : ℕ) : ℕ := freshBase n w a b output+2*n*n
def productBase (n w a b output : ℕ) : ℕ := rightBase n w a b output+2*n*w

def allocationArguments : List Assignment := [
  .literal 1710 0,.literal 1711 2,.mul 1712 1700 1700,.mul 1712 1712 1711,
  .mul 1713 1700 1701,.mul 1713 1713 1711,
  .add 1705 1702 1703,.add 1705 1705 1704,.add 1705 1705 1712,
  .add 1705 1705 1713,.add 1705 1705 1713,
  .add 1706 1705 1712,.add 1707 1706 1713]

def leftArguments : List Assignment := [
  .add 1500 1700 1710,.add 1501 1700 1710,.add 1502 1702 1710,.add 1503 1705 1710]
def rightArguments : List Assignment := [
  .add 1500 1701 1710,.add 1501 1700 1710,.add 1502 1703 1710,.add 1503 1706 1710]
def productArguments : List Assignment := [
  .add 1600 1700 1710,.add 1601 1701 1710,.add 1602 1705 1710,
  .add 1603 1706 1710,.add 1604 1707 1710]
def outputArguments : List Assignment := [
  .add 1500 1700 1710,.add 1501 1701 1710,.add 1502 1707 1710,.add 1503 1704 1710]

def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program := [
  program allocationArguments,program leftArguments,NLARectangularConjugateTranspose.transposeProgram,
  program rightArguments,NLARectangularConjugateTranspose.transposeProgram,
  program productArguments,NLADenseSkinnyProgram.denseSkinnyProgram scheme,
  program outputArguments,NLARectangularConjugateTranspose.transposeProgram]

def skinnyDenseProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (programSize (sources scheme))++[.halt]

def rootClock (q R n w : ℕ) : ℕ := NLADenseSkinnyRoot.rootClock q R n w+480*(n+w+1)^2+39

def workspaceEnd (q R n w a b output : ℕ) : ℕ := max
  (NLARectangularConjugateTranspose.workspaceEnd n n a (freshBase n w a b output)) (max
  (NLARectangularConjugateTranspose.workspaceEnd w n b (rightBase n w a b output)) (max
  (NLADenseSkinnyGridInvariant.workspaceEnd q R n w (freshBase n w a b output)
    (rightBase n w a b output) (productBase n w a b output))
  (NLARectangularConjugateTranspose.workspaceEnd n w (productBase n w a b output) output)))

structure Inputs (n w a b output : ℕ) (s : MachineState) : Prop where
  n_eq : s.indices 1700 = n
  w_eq : s.indices 1701 = w
  left_eq : s.indices 1702 = a
  right_eq : s.indices 1703 = b
  output_eq : s.indices 1704 = output

structure Caches (n w a b output : ℕ) (s : MachineState) : Prop extends Inputs n w a b output s where
  fresh_eq : s.indices 1705 = freshBase n w a b output
  right_base : s.indices 1706 = rightBase n w a b output
  product_base : s.indices 1707 = productBase n w a b output
  zero : s.indices 1710 = 0

end NLASkinnyDenseProgram
