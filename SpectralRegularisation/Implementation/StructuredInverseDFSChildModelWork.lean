module

public import SpectralRegularisation.Implementation.StructuredInverseDFSChildCopyRootWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSChildModel
open Matrix DeterministicSpectralRegularisation NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSNodeModel NLAStructuredInverseDFSPreparedNode
  NLAStructuredInverseDFSChildCopyProgram
open scoped ComplexOrder

def sourceValues (N n w base : ℕ) (second : Bool) (memory : ℕ → ℝ) (i : Fin n) : ℂ :=
  NLANodewiseQuotient.complexWord memory (source N n w base second 3+2*i.val)

/-- The selected ordinary source arrays, not a supplied child inverse or trace.
The first/second parent clients below discharge these conditions. -/
structure SourceCertificate (N n w base : ℕ) (second : Bool) (memory : ℕ → ℝ) : Prop where
  positive : (readRect memory (source N n w base second 0) n n).PosDef
  displacement : diagonal (sourceValues N n w base second memory)*readRect memory (source N n w base second 0) n n-
    readRect memory (source N n w base second 0) n n*diagonal (sourceValues N n w base second memory) =
      readRect memory (source N n w base second 1) n w*readRect memory (source N n w base second 2) w n
  injective : Function.Injective (sourceValues N n w base second memory)

theorem copied_node_values (N n w base : ℕ) (second : Bool) (original actual : ℕ → ℝ)
    (hViews : ∀ step ∈ steps,
      readRect actual (target N n w base step) (rows n w step) (cols n w step) =
        readRect original (source N n w base second step) (rows n w step) (cols n w step)) :
    nodeValues n w (NLAStructuredInverseDFSLayout.childBase N n w base) actual =
      sourceValues N n w base second original := by
  have hWords := hViews 3 (by simp [steps])
  change readRect actual (inputNodes n w (NLAStructuredInverseDFSLayout.childBase N n w base)) n 1 =
    readRect original (source N n w base second 3) n 1 at hWords
  funext i
  have h := congrArg (fun A => A i 0) hWords
  simpa [nodeValues,sourceValues,readRect,NLANodewiseQuotient.complexWord] using h

theorem copied_node_certificate (N n w base : ℕ) (second : Bool) (original actual : ℕ → ℝ)
    (hSource : SourceCertificate N n w base second original)
    (hViews : ∀ step ∈ steps,
      readRect actual (target N n w base step) (rows n w step) (cols n w step) =
        readRect original (source N n w base second step) (rows n w step) (cols n w step)) :
    NodeInput n w (NLAStructuredInverseDFSLayout.childBase N n w base) actual := by
  have hA := hViews 0 (by simp [steps])
  have hU := hViews 1 (by simp [steps])
  have hV := hViews 2 (by simp [steps])
  change readRect actual (NLAStructuredInverseDFSLayout.childBase N n w base) n n =
    readRect original (source N n w base second 0) n n at hA
  change readRect actual (inputU n w (NLAStructuredInverseDFSLayout.childBase N n w base)) n w =
    readRect original (source N n w base second 1) n w at hU
  change readRect actual (inputV n w (NLAStructuredInverseDFSLayout.childBase N n w base)) w n =
    readRect original (source N n w base second 2) w n at hV
  have hNodes := copied_node_values N n w base second original actual hViews
  constructor
  · rw [hA];exact hSource.positive
  · rw [hA,hU,hV,hNodes];exact hSource.displacement
  · rw [hNodes];exact hSource.injective

theorem first_source_certificate (n w base : ℕ) (original actual : ℕ → ℝ)
    (hInput : NodeInput (n+n) w base original) (hG : Gathered n w base original actual)
    (hLow : ∀ x, base ≤ x → x < inputEnd (n+n) w base → actual x=original x) :
    SourceCertificate (n+n) n w base false actual := by
  have hDisp := gathered_original_displacement n w base original actual hInput hG hLow
  rw [←hG.principal_eq] at hDisp
  have hPrincipal := (gathered_positive n w base original actual hInput hG).2
  have hInjective := (gathered_nodes_injective_apart n w base original actual hInput hLow).1
  constructor
  · exact hPrincipal
  · exact (NLAStructuredSchurBlockDisplacement.block_relations
      (readRect actual (principal (n+n) n w base) n n)
      (diagonal (NLAStructuredInverseSchurModel.leftValues (firstData (n+n) n w base) actual))
      (readRect actual (lowerRight (n+n) n w base) n n)
      (diagonal (NLAStructuredInverseSchurModel.rightValues (firstData (n+n) n w base) actual))
      (readRect actual (upper (n+n) n w base) n n) (readRect actual (lower (n+n) n w base) n n)
      (readRect actual (inputU (n+n) w base) n w)
      (readRect actual (inputU (n+n) w base+2*n*w) n w)
      (readRect actual (leftV (n+n) n w base) w n)
      (readRect actual (rightV (n+n) n w base) w n) hDisp).1
  · exact hInjective

theorem second_source_certificate (N n w base : ℕ) (memory : ℕ → ℝ)
    (hPositive : (readRect memory (NLAStructuredInverseSchurProgram.schurBase (firstData N n w base)) n n).PosDef)
    (hDisp : diagonal (fun i : Fin n => NLAStructuredInverseSchurModel.rightValues (firstData N n w base) memory i)*
      readRect memory (NLAStructuredInverseSchurProgram.schurBase (firstData N n w base)) n n-
      readRect memory (NLAStructuredInverseSchurProgram.schurBase (firstData N n w base)) n n*
        diagonal (fun i : Fin n => NLAStructuredInverseSchurModel.rightValues (firstData N n w base) memory i) =
      readRect memory (NLAStructuredInverseSchurProgram.schurU (firstData N n w base)) n w*
        readRect memory (NLAStructuredInverseSchurProgram.schurV (firstData N n w base)) w n)
    (hInjective : Function.Injective (NLAStructuredInverseSchurModel.rightValues (firstData N n w base) memory)) :
    SourceCertificate N n w base true memory :=
  ⟨hPositive,hDisp,hInjective⟩

end NLAStructuredInverseDFSChildModel
