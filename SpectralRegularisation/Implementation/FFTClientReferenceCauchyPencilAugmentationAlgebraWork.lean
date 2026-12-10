module

/- Attributed higher-client port of ReferenceCauchyPencilAugmentationAlgebraWork; original
guarded source SHA256 41350bc0dcd07d3b853991c47a66ad0093aa2470bbd8cbd157e1f3b56177fcdb.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.ReferenceCauchyPencilAugmentationRootWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilCharpolyValuesWork
public import SpectralRegularisation.Implementation.RootRankOneAugmentationWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilAugmentationAlgebra
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAReferenceCauchyPencilAugmentationData NLAFFTClientReferenceCauchyPencilCharpolyValues
open NLARootRankOneAugmentation

def augmentedMatrix (n k lambda K L R x y : ℕ) (memory : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
 representedMatrix n k lambda K L R memory+
   outerProduct (lambdaVector n x memory) (fun j=>star (lambdaVector n y memory j))

theorem actual_small (radix n k K L R x y A ticks : ℕ) (initial final : MachineState)
    (h : NLAReferenceCauchyPencilAugmentationRoot.Output radix n k K L R x y A ticks initial final) :
    smallMatrix (k+1) (kBase k A) final.memory=augmentK (smallMatrix k K initial.memory) := by
  have hBottom (j : ℕ) :
      readComplex final.memory (kBase k A) (k*(k+1)+j)=readComplex final.memory (kBottom k A) j := by
    simpa only [kBottom] using
      (NLAOrdinaryComplexConcatenateRoot.shifted_read final.memory (kBase k A) (k*(k+1)) j).symm
  funext i j
  refine Fin.lastCases ?_ (fun a=>?_) i
  · refine Fin.lastCases ?_ (fun b=>?_) j
    · simpa only [smallMatrix,Fin.val_last,augmentK,Fin.lastCases_last] using
        (hBottom k).trans h.kBottomLast
    · simpa only [smallMatrix,Fin.val_last,Fin.val_castSucc,augmentK,
        Fin.lastCases_last,Fin.lastCases_castSucc] using (hBottom b.val).trans (h.kBottomZeros b.val b.isLt)
  · refine Fin.lastCases ?_ (fun b=>?_) j
    · simpa only [smallMatrix,Fin.val_last,Fin.val_castSucc,augmentK,
        Fin.lastCases_last,Fin.lastCases_castSucc] using h.kTopLast a.val a.isLt
    · simpa only [smallMatrix,Fin.val_castSucc,augmentK,Fin.lastCases_castSucc] using
        h.kTop a.val a.isLt b.val b.isLt

theorem actual_left (radix n k K L R x y A ticks : ℕ) (initial final : MachineState)
    (h : NLAReferenceCauchyPencilAugmentationRoot.Output radix n k K L R x y A ticks initial final) :
    leftMatrix n (k+1) (lBase k A) final.memory=
      augmentL (leftMatrix n k L initial.memory) (lambdaVector n y initial.memory) := by
  funext i j
  refine Fin.lastCases ?_ (fun a=>?_) i
  · simpa only [leftMatrix,lambdaVector,Fin.val_last,augmentL,Fin.lastCases_last] using h.leftLast j.val j.isLt
  · have hr:=Nat.mul_le_mul_right n (show a.val+1 ≤ k by omega)
    have hi : a.val*n+j.val < k*n := by nlinarith only [hr,j.isLt]
    simpa only [leftMatrix,Fin.val_castSucc,augmentL,Fin.lastCases_castSucc] using h.left (a.val*n+j.val) hi

theorem actual_right (radix n k K L R x y A ticks : ℕ) (initial final : MachineState)
    (h : NLAReferenceCauchyPencilAugmentationRoot.Output radix n k K L R x y A ticks initial final) :
    rightMatrix n (k+1) (rBase n k A) final.memory=
      augmentR (rightMatrix n k R initial.memory) (lambdaVector n x initial.memory) := by
  funext i j
  refine Fin.lastCases ?_ (fun a=>?_) j
  · simpa only [rightMatrix,lambdaVector,Fin.val_last,augmentR,Fin.lastCases_last] using h.rightLast i.val i.isLt
  · simpa only [rightMatrix,Fin.val_castSucc,augmentR,Fin.lastCases_castSucc] using h.right i.val i.isLt a.val a.isLt

theorem represented_augmented (radix n k lambda K L R x y A ticks : ℕ) (initial final : MachineState)
    (h : NLAReferenceCauchyPencilAugmentationRoot.Output radix n k K L R x y A ticks initial final)
    (hlambda : lambda+2*n ≤ A) :
    representedMatrix n (k+1) lambda (kBase k A) (lBase k A) (rBase n k A) final.memory=
      augmentedMatrix n k lambda K L R x y initial.memory := by
  have hLambda : lambdaVector n lambda final.memory=lambdaVector n lambda initial.memory := by
    funext i
    exact h.frame.read_before lambda n i.val hlambda i.isLt
  rw [representedMatrix,NLAReferenceCauchyPencilCharpoly.updatedMatrix,hLambda,
    actual_small radix n k K L R x y A ticks initial final h,
    actual_left radix n k K L R x y A ticks initial final h,
    actual_right radix n k K L R x y A ticks initial final h]
  exact augmented_add (Matrix.diagonal (lambdaVector n lambda initial.memory))
    (smallMatrix k K initial.memory) (leftMatrix n k L initial.memory)
    (rightMatrix n k R initial.memory) (lambdaVector n x initial.memory) (lambdaVector n y initial.memory)

theorem pencil_identity (n k lambda K L R x y : ℕ) (memory : ℕ → ℝ) (t : ℂ) :
    (representedMatrix n k lambda K L R memory+
      t • outerProduct (lambdaVector n x memory) (fun j=>star (lambdaVector n y memory j))).charpoly=
      (representedMatrix n k lambda K L R memory).charpoly-
        Polynomial.C t*((representedMatrix n k lambda K L R memory).charpoly-
          (augmentedMatrix n k lambda K L R x y memory).charpoly) := by
  simpa only [augmented_add,augmentedMatrix,representedMatrix,
    NLAReferenceCauchyPencilCharpoly.updatedMatrix] using
    augmented_pencil (Matrix.diagonal (lambdaVector n lambda memory)) (smallMatrix k K memory)
      (leftMatrix n k L memory) (rightMatrix n k R memory)
      (lambdaVector n x memory) (lambdaVector n y memory) t

end NLAFFTClientReferenceCauchyPencilAugmentationAlgebra
