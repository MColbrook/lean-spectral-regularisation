module

public import SpectralRegularisation.Implementation.UniformMatrixRootWork

@[expose] public section

noncomputable section
namespace NLAPositiveInverseLayout
open NLAMatrixRootSetup NLAUniformMatrixRoot

/-- A fixed coefficient depending only on the once-chosen matrix scheme. -/
def arenaCoefficient (q R : ℕ) : ℕ := 128+4*(R*q*q)+32*(q*q)
def slot (base n offset : ℕ) : ℕ := base+offset*n*n
def output (base n : ℕ) : ℕ := slot base n 2
def productScratch (base n : ℕ) : ℕ := slot base n 28
def childBase (q R base n : ℕ) : ℕ := base+arenaCoefficient q R*n*n
def arenaEnd (q R base n : ℕ) : ℕ := base+2*arenaCoefficient q R*n*n

theorem arenaCoefficient_ge (q R : ℕ) : 128 ≤ arenaCoefficient q R := by
  unfold arenaCoefficient
  omega

theorem source_slot_before_product (base n d offset : ℕ) (hD : d ≤ n) (hOffset : offset ≤ 26) :
    slot base n offset+2*d*d ≤ productScratch base n := by
  have hSquare := Nat.mul_self_le_mul_self hD
  have hMul := Nat.mul_le_mul_right (n*n) hOffset
  unfold productScratch slot
  nlinarith only [hSquare,hMul]

theorem rawEnd_product (base n d a b : ℕ)
    (hA : a+2*d*d ≤ productScratch base n) (hB : b+2*d*d ≤ productScratch base n) :
    rawEnd d a b (productScratch base n) = productScratch base n+2*d*d := by
  unfold rawEnd
  rw [max_eq_right]
  exact max_le (by omega) (by omega)

/-- Every checked matrix-root call uses the shared highest temporary output.
Its automatically allocated table/padding/stack fits before the child arena;
other live local matrices all lie below that output. -/
theorem fast_workspace_before_child (q R base n d a b : ℕ) (hq : 2 ≤ q)
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hD : d ≤ n)
    (hA : a+2*d*d ≤ productScratch base n) (hB : b+2*d*d ≤ productScratch base n) :
    workspaceEnd q R d a b (productScratch base n) ≤ childBase q R base n := by
  have hPad : q^(Nat.clog q d) ≤ q*n := by
    have h := NLAFixedRankMatrixRecursion.paddedOrder_lt q d hq
    rw [Nat.max_eq_right hd] at h
    exact h.le.trans (Nat.mul_le_mul_left q hD)
  have hPadSquare := Nat.mul_self_le_mul_self hPad
  have hDq : d ≤ q^d := (Nat.lt_pow_self (by omega : 1 < q) : d < q^d).le
  have hLog : Nat.clog q d ≤ d := Nat.clog_le_of_le_pow hDq
  have hOneSquare : 1 ≤ n*n := by nlinarith only [hn]
  have hNSquare : n ≤ n*n := by nlinarith only [hn]
  have hTable : 3*(R*q*q) ≤ 3*(R*q*q)*(n*n) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (3*(R*q*q)) hOneSquare
  have hDimSquare := Nat.mul_self_le_mul_self hD
  have hOutput : productScratch base n+2*d*d ≤ base+30*(n*n) := by
    unfold productScratch slot
    nlinarith only [hDimSquare]
  have hPadding : 16*q^(Nat.clog q d)*q^(Nat.clog q d) ≤ 16*(q*q)*(n*n) := by
    calc
      _ = 16*(q^(Nat.clog q d)*q^(Nat.clog q d)) := by ring
      _ ≤ 16*(q*n*(q*n)) := Nat.mul_le_mul_left 16 hPadSquare
      _ = _ := by ring
  have hLogarithm : 3*Nat.clog q d ≤ 3*(n*n) :=
    Nat.mul_le_mul_left 3 (hLog.trans (hD.trans hNSquare))
  have hCoefficient : 33+3*(R*q*q)+16*(q*q) ≤ arenaCoefficient q R := by
    unfold arenaCoefficient
    omega
  unfold workspaceEnd
  rw [rawEnd_product base n d a b hA hB]
  calc
    _ ≤ (base+30*(n*n))+3*(R*q*q)*(n*n)+16*(q*q)*(n*n)+3*(n*n) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hOutput hTable) hPadding) hLogarithm
    _ = base+(33+3*(R*q*q)+16*(q*q))*(n*n) := by ring
    _ ≤ base+arenaCoefficient q R*(n*n) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right (n*n) hCoefficient) base
    _ = childBase q R base n := by unfold childBase;ring

theorem product_output_before_child (q R base n d : ℕ) (hD : d ≤ n) :
    productScratch base n+2*d*d ≤ childBase q R base n := by
  have hSquare := Nat.mul_self_le_mul_self hD
  have hCoeff := arenaCoefficient_ge q R
  have hMul := Nat.mul_le_mul_right (n*n) hCoeff
  unfold productScratch childBase slot
  nlinarith only [hSquare,hMul]

theorem child_arena_inside (q R base n d : ℕ) (hD : 2*d ≤ n) :
    arenaEnd q R (childBase q R base n) d ≤ arenaEnd q R base n := by
  have hSquare := Nat.mul_self_le_mul_self hD
  have hMul := Nat.mul_le_mul_left (arenaCoefficient q R) hSquare
  unfold arenaEnd childBase
  nlinarith only [hMul]

theorem output_before_child (q R base n : ℕ) :
    output base n+2*n*n ≤ childBase q R base n := by
  have hCoeff := arenaCoefficient_ge q R
  have hMul := Nat.mul_le_mul_right (n*n) hCoeff
  unfold output slot childBase
  nlinarith only [hMul]

/-- Three relative fields suffice; absolute arena/stack addresses are never
encoded as reals and never enter the natural decoder cost. -/
theorem return_decode_local (n stage d : ℕ) (hn : 1 ≤ n) (hStage : stage ≤ 1) (hD : d ≤ n) :
    NLANaturalStackFrames.decodeWork [n,stage,d] ≤ 3*n := by
  have h := NLAUniformMatrixSchedulerTerms.three_field_decodeWork_le n stage d
  omega

end NLAPositiveInverseLayout
