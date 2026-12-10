module

public import SpectralRegularisation.Implementation.SourceStructuredGramAlgebraWork
public import SpectralRegularisation.Implementation.SkinnyDenseRootWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceGramThinProgram
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

/-- Original Y,U and fresh destinations for Uᴴ and UᴴY. All six metadata
words are ordinary runtime naturals. No prepared adjoint or thin product. -/
structure Inputs (n w y u adjoint product : ℕ) (s : MachineState) : Prop where
  order : s.indices 7500=n
  width : s.indices 7501=w
  y_eq : s.indices 7502=y
  u_eq : s.indices 7503=u
  adjoint_eq : s.indices 7504=adjoint
  product_eq : s.indices 7505=product

def adjointArguments : List Assignment := [
  .literal 7510 0,.add 1500 7500 7510,.add 1501 7501 7510,
  .add 1502 7503 7510,.add 1503 7504 7510]

def productArguments : List Assignment := [
  .add 1700 7500 7510,.add 1701 7501 7510,.add 1702 7502 7510,
  .add 1703 7504 7510,.add 1704 7505 7510]

def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program := [
  program adjointArguments,NLARectangularConjugateTranspose.transposeProgram,
  program productArguments,NLASkinnyDenseProgram.skinnyDenseProgram scheme]

def thinProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (programSize (sources scheme))++[.halt]

def clock (q R n w : ℕ) : ℕ :=
  80*(n+w+1)^2+NLASkinnyDenseProgram.rootClock q R n w+14

def finish (q R n w y u adjoint product : ℕ) : ℕ := max
  (NLARectangularConjugateTranspose.workspaceEnd n w u adjoint)
  (max (product+2*w*n) (NLASkinnyDenseProgram.workspaceEnd q R n w y adjoint product))

theorem adjoint_arguments_frame (s : MachineState) (i : ℕ) (hi : 7520 ≤ i) :
    (run adjointArguments s).indices i=s.indices i := by
  apply run_index_outside
  simp [adjointArguments,destination]
  omega

theorem adjoint_arguments_inputs (n w y u adjoint product : ℕ) (s : MachineState)
    (h : Inputs n w y u adjoint product s) :
    NLARectangularConjugateTranspose.Inputs n w u adjoint (run adjointArguments s) ∧
      (run adjointArguments s).indices 7510=0 := by
  constructor
  · constructor <;> simp [adjointArguments,run,applyAssignment,value,destination,h.order,h.width,h.u_eq,h.adjoint_eq]
  · simp [adjointArguments,run,applyAssignment,value,destination]

theorem adjoint_arguments_input_frame (n w y u adjoint product : ℕ) (s : MachineState)
    (h : Inputs n w y u adjoint product s) :
    Inputs n w y u adjoint product (run adjointArguments s) := by
  constructor <;> simp [adjointArguments,run,applyAssignment,value,destination,
    h.order,h.width,h.y_eq,h.u_eq,h.adjoint_eq,h.product_eq]

theorem product_arguments_frame (s : MachineState) (i : ℕ) (hi : 1730 ≤ i) :
    (run productArguments s).indices i=s.indices i := by
  apply run_index_outside
  simp [productArguments,destination]
  omega

theorem product_arguments_inputs (n w y u adjoint product : ℕ) (s : MachineState)
    (h : Inputs n w y u adjoint product s) (hZero : s.indices 7510=0) :
    NLASkinnyDenseProgram.Inputs n w y adjoint product (run productArguments s) := by
  constructor <;> simp [productArguments,run,applyAssignment,value,destination,hZero,
    h.order,h.width,h.y_eq,h.adjoint_eq,h.product_eq]

theorem input_transfer (n w y u adjoint product : ℕ) {s t : MachineState}
    (h : Inputs n w y u adjoint product s)
    (hi : ∀ i, 7500 ≤ i → i ≤ 7505 → t.indices i=s.indices i) :
    Inputs n w y u adjoint product t := by
  exact ⟨(hi 7500 (by decide) (by decide)).trans h.order,
    (hi 7501 (by decide) (by decide)).trans h.width,
    (hi 7502 (by decide) (by decide)).trans h.y_eq,
    (hi 7503 (by decide) (by decide)).trans h.u_eq,
    (hi 7504 (by decide) (by decide)).trans h.adjoint_eq,
    (hi 7505 (by decide) (by decide)).trans h.product_eq⟩

end NLASourceGramThinProgram
