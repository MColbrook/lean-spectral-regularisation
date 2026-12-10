module

public import SpectralRegularisation.Implementation.RootBatchPhysicalPhaseAppendWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPencilSimilarityWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilPairRootWork

@[expose] public section

/-! The characteristic-pair producer works on a diagonal reference plus
all retained coordinate outer products. Its ordinary row convention
matches the actual matrix update, including complex conjugation. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLAFFTClientReferenceCauchyPencilCharpolyValues

def coord {n : ℕ} (r : Term n) : CMatrix n := r.t • rowOuter r.a r.b

theorem coord_similarity {n : ℕ} (X W : CMatrix n) (r : Term n) :
    X*coord r*W=actual X W r := by
  change X*(r.t • Matrix.vecMulVec r.a r.b)*W=r.t • Matrix.vecMulVec _ _
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]

theorem history_similarity {n : ℕ} (S X W : CMatrix n) (base k : ℕ) (mem : ℕ→ℝ) :
    currentMatrix (X*S*W) X W base k mem =
      X*(S+∑ j∈Finset.range k,coord (storedTerm n (recordBase n base j) mem))*W := by
  induction k with
  | zero => simp [currentMatrix]
  | succ k ih =>
    rw [currentMatrix,Finset.sum_range_succ,←add_assoc,←currentMatrix,ih,
      Finset.sum_range_succ,←add_assoc]
    simp only [Matrix.mul_add,Matrix.add_mul,coord_similarity]

def ledgerTerms {n : ℕ} (seed : Term n) (base k : ℕ) (mem : ℕ→ℝ) : Fin (k+1)→Term n :=
  Fin.cases seed (fun j=>storedTerm n (recordBase n base j.val) mem)

theorem ledger_coords {n : ℕ} (μ : Fin n→ℂ) (seed : Term n) (X W : CMatrix n) (base k : ℕ) (mem : ℕ→ℝ) :
    currentMatrix (X*(Matrix.diagonal μ+coord seed)*W) X W base k mem=
      X*(Matrix.diagonal μ+∑ j,coord (ledgerTerms seed base k mem j))*W := by
  rw [history_similarity,Fin.sum_univ_succ]
  simp only [ledgerTerms,Fin.cases_zero,Fin.cases_succ,add_assoc]
  congr 3
  rw [Finset.sum_range]

theorem read_low_rank {n h lambda K L R : ℕ} (μ : Fin n→ℂ) (terms : Fin h→Term n) (mem : ℕ→ℝ)
    (roots : lambdaVector n lambda mem=μ)
    (weights : smallMatrix h K mem=Matrix.diagonal (fun j=>(terms j).t))
    (rows : leftMatrix n h L mem=fun i j=>(terms i).b j)
    (cols : rightMatrix n h R mem=fun i j=>(terms j).a i) :
    representedMatrix n h lambda K L R mem=Matrix.diagonal μ+∑ j,coord (terms j) := by
  unfold representedMatrix NLAReferenceCauchyPencilCharpoly.updatedMatrix
  rw [roots]
  congr 1
  ext i j
  rw [Matrix.mul_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro l hl
  rw [weights,Matrix.diagonal_mul]
  have rc:=congrFun (congrFun cols i) l
  have rr:=congrFun (congrFun rows l) j
  change rightMatrix n h R mem i l=(terms l).a i at rc
  change leftMatrix n h L mem l j=(terms l).b j at rr
  rw [rc,rr]
  change _=(terms l).t*((terms l).a i*(terms l).b j)
  ring

theorem actual_direction_coords {n : ℕ} (X W : CMatrix n) (a : MachineState) :
    actualDirection X W a=rowOuter (X *ᵥ (inputTerm n a).a) ((inputTerm n a).b ᵥ* W) := by
  ext i j;simp [actualDirection,Gather.rankDirection,outerProduct,termLeft,termRight,
    Gather.realisedLeft,Gather.realisedRight,rowOuter]

end NLARootBatch.Log
end
