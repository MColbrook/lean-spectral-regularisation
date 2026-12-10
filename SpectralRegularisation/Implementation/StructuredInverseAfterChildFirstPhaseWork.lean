module

public import SpectralRegularisation.Implementation.StructuredInverseAfterChildRootWork
public import SpectralRegularisation.Implementation.StructuredInverseBlockProductsWork

@[expose] public section

noncomputable section
namespace NLAStructuredInverseAfterChildFirstPhase
open Matrix DeterministicSpectralRegularisation NLARectangularCropRoot NLAStructuredInverseAfterChildModel
  NLAStructuredInverseSchurModel NLAStructuredInverseSchurRepresentation

def fromFirstData (f : NLAStructuredInverseSchurProgram.Data) (childInverse base output : ℕ) :
    NLAStructuredInverseAfterChildProgram.Data :=
  ⟨f.n,f.w,f.k,childInverse,NLAStructuredInverseSchurProgram.upperSolve f,
    NLAStructuredInverseSchurProgram.lowerSolve f,NLAStructuredInverseSchurProgram.leftFactor f,
    NLAStructuredInverseSchurProgram.rightFactor f,NLAStructuredInverseSchurProgram.schurU f,
    NLAStructuredInverseSchurProgram.schurV f,NLAStructuredInverseSchurProgram.schurBase f,
    f.leftNodes,f.rightNodes,base,output⟩

/-- This discharges the after-child algebra interface from the actual first
phase's stored-array postconditions and the second recursive inverse contract. -/
theorem algebra_from_first_phase (f : NLAStructuredInverseSchurProgram.Data)
    (childInverse base output : ℕ) (original : ℕ → ℝ) (s : MachineState)
    (hLayout : NLAStructuredInverseSchurProgram.Layout f) (M : CMatrix f.n)
    (hKM : readRect original f.k f.n f.n*M = 1) (hMK : M*readRect original f.k f.n f.n = 1)
    (hDisp : OriginalDisplacement f original M) (hLive : LiveValues f original s)
    (hP : readRect s.memory (NLAStructuredInverseSchurProgram.upperSolve f) f.n f.n = P f original)
    (hQ : readRect s.memory (NLAStructuredInverseSchurProgram.lowerSolve f) f.n f.n = Q f original)
    (hS : readRect s.memory (NLAStructuredInverseSchurProgram.schurBase f) f.n f.n = S f original)
    (hTS : readRect s.memory childInverse f.n f.n*readRect s.memory (NLAStructuredInverseSchurProgram.schurBase f) f.n f.n = 1)
    (hST : readRect s.memory (NLAStructuredInverseSchurProgram.schurBase f) f.n f.n*readRect s.memory childInverse f.n f.n = 1) :
    AlgebraInputs (fromFirstData f childInverse base output) s.memory := by
  have hNodes := LiveValues.nodes f original s hLive hLayout
  have hK : readRect s.memory f.k f.n f.n = readRect original f.k f.n f.n :=
    NLASkinnyDenseSetup.readRect_low_frame original s.memory f.k f.n f.n f.base hLayout.1 hLive.source_memory
  have hPrincipal := (NLAStructuredSchurBlockDisplacement.block_relations M
    (diagonal (NLAStructuredInverseSchurModel.leftValues f original)) (readRect original f.lowerRight f.n f.n)
    (diagonal (NLAStructuredInverseSchurModel.rightValues f original))
    (readRect original f.b f.n f.n) (readRect original f.c f.n f.n)
    (readRect original f.u1 f.n f.w) (readRect original f.u2 f.n f.w)
    (readRect original f.v1 f.w f.n) (readRect original f.v2 f.w f.n) hDisp).1
  have hInverse := NLAStructuredCorrection.inverse_displacement_factors
    (diagonal (NLAStructuredInverseSchurModel.leftValues f original))
    (diagonal (NLAStructuredInverseSchurModel.leftValues f original)) M (readRect original f.k f.n f.n)
    (readRect original f.u1 f.n f.w) (readRect original f.v1 f.w f.n) hMK hKM hPrincipal
  constructor
  · change diagonal (NLAStructuredInverseSchurModel.leftValues f s.memory)*readRect s.memory f.k f.n f.n-
      readRect s.memory f.k f.n f.n*diagonal (NLAStructuredInverseSchurModel.leftValues f s.memory) =
      -(readRect s.memory (NLAStructuredInverseSchurProgram.leftFactor f) f.n f.w*
        readRect s.memory (NLAStructuredInverseSchurProgram.rightFactor f) f.w f.n)
    rw [hK,hNodes.1,hLive.left_eq,hLive.right_eq]
    simpa only [LU,RV,Matrix.neg_mul] using hInverse
  · change diagonal (NLAStructuredInverseSchurModel.leftValues f s.memory)*
      readRect s.memory (NLAStructuredInverseSchurProgram.upperSolve f) f.n f.n-
      readRect s.memory (NLAStructuredInverseSchurProgram.upperSolve f) f.n f.n*
        diagonal (NLAStructuredInverseSchurModel.rightValues f s.memory) =
      readRect s.memory (NLAStructuredInverseSchurProgram.leftFactor f) f.n f.w*
        readRect s.memory (NLAStructuredInverseSchurProgram.schurV f) f.w f.n
    rw [hP,hNodes.1,hNodes.2,hLive.left_eq,hLive.v_eq]
    exact upper_displacement f original M hKM hMK hDisp
  · change diagonal (NLAStructuredInverseSchurModel.rightValues f s.memory)*
      readRect s.memory (NLAStructuredInverseSchurProgram.lowerSolve f) f.n f.n-
      readRect s.memory (NLAStructuredInverseSchurProgram.lowerSolve f) f.n f.n*
        diagonal (NLAStructuredInverseSchurModel.leftValues f s.memory) =
      readRect s.memory (NLAStructuredInverseSchurProgram.schurU f) f.n f.w*
        readRect s.memory (NLAStructuredInverseSchurProgram.rightFactor f) f.w f.n
    rw [hQ,hNodes.1,hNodes.2,hLive.u_eq,hLive.right_eq]
    exact lower_displacement f original M hKM hMK hDisp
  · change diagonal (NLAStructuredInverseSchurModel.rightValues f s.memory)*
      readRect s.memory (NLAStructuredInverseSchurProgram.schurBase f) f.n f.n-
      readRect s.memory (NLAStructuredInverseSchurProgram.schurBase f) f.n f.n*
        diagonal (NLAStructuredInverseSchurModel.rightValues f s.memory) =
      readRect s.memory (NLAStructuredInverseSchurProgram.schurU f) f.n f.w*
        readRect s.memory (NLAStructuredInverseSchurProgram.schurV f) f.w f.n
    rw [hS,hNodes.2,hLive.u_eq,hLive.v_eq]
    exact schur_displacement f original M hKM hMK hDisp
  · exact hTS
  · exact hST

end NLAStructuredInverseAfterChildFirstPhase
