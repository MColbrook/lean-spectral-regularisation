module

public import SpectralRegularisation.Implementation.StructuredInverseDFSGatherTracesWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSPreparationModel
open Matrix DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram NLAStructuredInverseDFSGatherProgram
  NLAStructuredInverseDFSGatherCall

structure CoreInputs (N n w base : ℕ) (s : MachineState) : Prop where
  dimension : s.indices 6000 = N
  half : s.indices 6002 = n
  width : s.indices 6004 = w
  base_eq : s.indices 6003 = base
  zero : s.indices 6010 = 0
  two : s.indices 6012 = 2

theorem CoreInputs.transfer (N n w base : ℕ) {s t : MachineState} (h : CoreInputs N n w base s)
    (hi : ∀ i, 6000 ≤ i → i ≤ 6012 → t.indices i = s.indices i) : CoreInputs N n w base t :=
  ⟨(hi 6000 (by decide) (by decide)).trans h.dimension,(hi 6002 (by decide) (by decide)).trans h.half,
   (hi 6004 (by decide) (by decide)).trans h.width,(hi 6003 (by decide) (by decide)).trans h.base_eq,
   (hi 6010 (by decide) (by decide)).trans h.zero,(hi 6012 (by decide) (by decide)).trans h.two⟩

theorem strided_low_frame (original actual : ℕ → ℝ) (source rows stride cols stop : ℕ)
    (hCols : cols ≤ stride) (hEnd : source+2*rows*stride ≤ stop)
    (hLow : ∀ x, x < stop → actual x = original x) :
    stridedRect actual source rows stride cols = stridedRect original source rows stride cols := by
  funext i j
  have hRow := Nat.mul_le_mul_left stride (Nat.succ_le_iff.mpr i.isLt)
  have hCol : j.val+1 ≤ stride := (Nat.succ_le_iff.mpr j.isLt).trans hCols
  apply Complex.ext <;> simp only [stridedRect]
  · exact hLow _ (by nlinarith)
  · exact hLow _ (by nlinarith)

theorem square_input_span (N n w base : ℕ) (hN : N = n+n) (row column : Fin 2) :
    base+2*(row.val*n*N+column.val*n)+2*n*N ≤ inputEnd N w base := by
  subst N
  fin_cases row <;> fin_cases column <;> dsimp [inputEnd,inputNodes,inputV,inputU] <;> nlinarith

theorem vector_input_span (N n w base : ℕ) (hN : N = n+n) (column : Fin 2) :
    inputV N w base+2*column.val*n+2*w*N ≤ inputEnd N w base := by
  subst N
  fin_cases column <;> dsimp [inputEnd,inputNodes] <;> nlinarith

theorem target_order (N n w base : ℕ) :
    principal N n w base+2*n*n = upper N n w base ∧
      upper N n w base+2*n*n = lower N n w base ∧
      lower N n w base+2*n*n = lowerRight N n w base ∧
      lowerRight N n w base+2*n*n = leftV N n w base ∧
      leftV N n w base+2*w*n = rightV N n w base ∧
      rightV N n w base+2*w*n = firstBase N n w base := by
  refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
  · dsimp only [rightV];ring
  · dsimp only [firstBase];ring

def preparationSources : List Program := [NLANaturalIndexCode.program layoutArguments]++
  NLAStructuredInverseDFSGatherProgram.sources

def preparationClock (n w : ℕ) : ℕ := (4*n+2*w)*(12*n+13)+166

end NLAStructuredInverseDFSPreparationModel
