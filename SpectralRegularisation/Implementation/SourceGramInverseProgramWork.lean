module

public import SpectralRegularisation.Implementation.SourceGramRootWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceGramInverseProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLASourceGramLayout NLASourceGramAllocation

/-- The computed Gram certificate, including its doubled width, is passed
by seven charged ordinary index assignments. anchor is the inverse output. -/
def inverseArguments : List Assignment := [
  .add 6900 8000 8010,.add 6901 8027 8010,.add 6902 8026 8010,
  .add 6903 8023 8010,.add 6904 8024 8010,.add 6905 8017 8010,
  .add 6906 8005 8010]

def sources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program := [
  NLASourceGramProgram.gramProgram scheme,program inverseArguments,
  NLAStructuredInverseArbitraryProgram.rootProgram scheme]

def inverseGramProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (sources scheme) 0 (programSize (sources scheme))++[.halt]

def clock (q R n w y u v anchor : ℕ) : ℕ :=
  NLASourceGramProgram.clock q R n w y u v anchor+
    NLAStructuredInverseArbitraryProgram.clock q R n (w+w)+10

theorem inverse_arguments_inputs (n w y u v anchor : ℕ) (s : MachineState)
    (h : Caches n w y u v anchor s) :
    NLAStructuredInverseArbitraryProgram.Inputs n (w+w)
      (NLASourceGramLayout.gram n w y u v anchor) (generatorLeft n w y u v anchor)
      (generatorRight n w y u v anchor) (rightNodes n w y u v anchor) anchor
      (run inverseArguments s) := by
  constructor <;> simp [inverseArguments,run,applyAssignment,value,destination,
    h.order,h.doubled_width,h.gram_eq,h.generator_left,h.generator_right,h.right_nodes,h.anchor_eq,h.zero]

theorem inverse_arguments_frame (s : MachineState) (i : ℕ) (hi : 7000 ≤ i) :
    (run inverseArguments s).indices i=s.indices i := by
  apply run_index_outside
  simp [inverseArguments,destination]
  omega

end NLASourceGramInverseProgram
