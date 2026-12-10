module

public import SpectralRegularisation.Implementation.RootFirstIndividualPenaltyEndpointWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentConjugateLoopWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilPairRootWork

@[expose] public section

/-! Source-first actual first-individual characteristic pencil.
The current seed/reference has exact displacement width0. The actual
adjusted coordinates110012=W*u and110013=vrow*X are used; nominal
110010/11 remain the penalty direction F0. The pair ABI multiplies
its ordinary row as stored: its outerProduct x (star y) cancels the
conjugation inside outerProduct. Slot50107 therefore reads110013 directly.
The actual conjugation loop is retained as an auxiliary output buffer;
its operations and memory writes remain fully charged and framed.
Private Nat+REAL126000..126199,borrowed Nat116060..116092.
The returned frontier is a LIVE-data boundary,not a promise that dead
scratch above it was untouched. peak explicitly frames all actual writes.
The next g/weighted-phase/update caller is separate; no PhaseChoice input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPencil
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open scoped Matrix.Norms.L2Operator

def cacheMap : List (ℕ×ℕ) :=
  [(126000,0),(126001,1),(126002,2),(126045,4500),(126031,31)]++
    (List.range 21).map (fun k=>(126115+k,15+k))

def initialAssignments : List Assignment :=
  [.literal 126090 0,.literal 126092 2]++
    cacheMap.map (fun x=>.add x.1 x.2 126090)++[
    .add 126020 126031 126090,.mul 126021 126000 126092,.add 126022 126020 126021,
    .add 116060 126000 126090,.add 116061 110013 126090,.add 116062 126020 126090,
    .literal 116070 0,.literal 116090 0,.literal 116091 1,.literal 116092 2]

def pairAssignments : List Assignment := [
  .add 50100 126000 126090,.literal 50101 0,.add 50102 120004 126090,
  .add 50103 126022 126090,.add 50104 126022 126090,.add 50105 126022 126090,
  .add 50106 110012 126090,.add 50107 110013 126090,.add 50108 126022 126090]

def finishAssignments : List Assignment := [
  .add 126150 15 126090,.add 126151 16 126090,.add 126152 17 126090,.add 126153 18 126090,
  .add 0 126000 126090,.add 1 126001 126090,.add 2 126002 126090,
  .add 4500 126045 126090]++
    ((List.range 21).filter (fun k=>decide (15+k≠31))).map
      (fun k=>.add (15+k) (126115+k) 126090)++[.add 31 126153 126090]

def saveProgram : Program := [.copy 126020 20 1,.copy 126021 21 2,.halt]
def restoreProgram : Program := [.copy 20 126020 1,.copy 21 126021 2,.halt]

def sources : List Program := [
  NLANaturalIndexCode.program initialAssignments,saveProgram,
  NLALocalIterationMixedMomentConjugateData.conjugateProgram,
  NLANaturalIndexCode.program pairAssignments,
  NLAFFTClientReferenceCauchyPencilPairProgram.pencilProgram 32,
  NLANaturalIndexCode.program finishAssignments,restoreProgram]

def size : ℕ := (sources.map List.length).sum
def program : Program := chainCode sources 0 size++[.halt]
def arena (n front : ℕ) : ℕ := front+2*n
def coefficientBase (n front : ℕ) : ℕ :=
  NLAFFTClientReferenceCauchyPencilPairProgram.coefficientBase n 0 (arena n front)
def liveEnd (n front : ℕ) : ℕ :=
  NLAFFTClientReferenceCauchyPencilPairProgram.scratch n (coefficientBase n front)
def peak (n front : ℕ) : ℕ :=
  max (arena n front)
    (NLAFFTClientReferenceCauchyPencilPairProgram.scratchEnd 32 n 0 (coefficientBase n front))
def clock (n : ℕ) : ℕ :=
  NLAFFTClientReferenceCauchyPencilPairProgram.clock 32 n 0+37*n+88

def B (n : ℕ) (s : MachineState) : CMatrix n :=
  NLARootLiteralFirstSelection.matrix n s 120001
def F (n : ℕ) (s : MachineState) : CMatrix n :=
  NLARootLocalStagePotential.rowOuter
    (NLAIndividualMatrixVector.readVector n s.memory (s.indices 110014))
    (NLAIndividualMatrixVector.readVector n s.memory (s.indices 110015))
def P (n : ℕ) (s : MachineState) : Polynomial ℂ := (B n s).charpoly
def Q (n : ℕ) (s : MachineState) : Polynomial ℂ :=
  P n s-(B n s+F n s).charpoly

structure Result (n : ℕ) (A : CMatrix n) (delta : ℝ) (seedProgram : Program)
    (p : NLARootLocalStagePotential.Parameters) (selected directions initial final : MachineState)
    (directionTicks : ℕ) : Prop where
  prior : NLARootFirstIndividualPenalty.Result n A delta seedProgram p selected directions initial directionTicks
  dimension : final.indices 0=n
  right_rank : final.indices 1=initial.indices 1
  left_rank : final.indices 2=initial.indices 2
  bits : final.indices 4500=initial.indices 4500
  reference : NLARootLiteralFirstSelection.Reference n A delta p final
  meanings : NLARootLiteralFirstSelection.SelectorMeaning initial final
  parameters : NLARootLiteralFirstSelection.ParameterWords n delta final p
  conjugate_pointer : final.indices 126020=initial.indices 31
  conjugate_words : ∀ i : Fin n,
    NLAPolynomialDegree.readComplex final.memory (final.indices 126020) i.val=
      star (NLAPolynomialDegree.readComplex initial.memory (initial.indices 110013) i.val)
  p_pointer : final.indices 126150=coefficientBase n (initial.indices 31)
  p1_pointer : final.indices 126151=
    NLAFFTClientReferenceCauchyPencilPairProgram.p1Base n (coefficientBase n (initial.indices 31))
  q_pointer : final.indices 126152=
    NLAFFTClientReferenceCauchyPencilPairProgram.qBase n (coefficientBase n (initial.indices 31))
  live_pointer : final.indices 126153=liveEnd n (initial.indices 31)
  frontier : final.indices 31=liveEnd n (initial.indices 31)
  growth : initial.indices 31 ≤ final.indices 31
  p_span : final.indices 126150+2*(n+1) ≤ final.indices 31
  p1_span : final.indices 126151+2*(n+1) ≤ final.indices 31
  q_span : final.indices 126152+2*(n+1) ≤ final.indices 31
  p_words : ∀ i : ℕ,i < n+1 →
    NLAPolynomialDegree.readComplex final.memory (final.indices 126150) i=(P n initial).coeff i
  p1_words : ∀ i : ℕ,i < n+1 →
    NLAPolynomialDegree.readComplex final.memory (final.indices 126151) i=(B n initial+F n initial).charpoly.coeff i
  q_words : ∀ i : ℕ,i < n+1 →
    NLAPolynomialDegree.readComplex final.memory (final.indices 126152) i=(Q n initial).coeff i
  pencil : ∀ t : ℂ,(B n initial+t • F n initial).charpoly=
    P n initial-Polynomial.C t*Q n initial
  monic : (P n initial).Monic
  degree : (P n initial).natDegree=n
  separable : (P n initial).Separable
  strict : (Q n initial).natDegree < n
  left_coordinates : NLAIndividualMatrixVector.readVector n initial.memory (initial.indices 110012)=
    (NLARootLiteralFirstSelection.matrix n initial 120003).mulVec
      (NLAIndividualMatrixVector.readVector n initial.memory (initial.indices 110014))
  right_coordinates : NLAIndividualMatrixVector.readVector n initial.memory (initial.indices 110013)=
    Matrix.vecMul (NLAIndividualMatrixVector.readVector n initial.memory (initial.indices 110015))
      (NLARootLiteralFirstSelection.matrix n initial 120002)
  coordinates_nonzero : ∀ i : Fin n,
    NLAPolynomialDegree.readComplex initial.memory (initial.indices 110012) i.val≠0 ∧
    NLAPolynomialDegree.readComplex initial.memory (initial.indices 110013) i.val≠0
  coefficient : NLAExponentialWeightCoefficientProgram.coefficientInput final=
    NLAExponentialWeightCoefficientProgram.coefficientInput initial
  coefficient_zero : NLAExponentialWeightCoefficientProgram.coefficientInput final=0
  direction_words : ∀ slot : ℕ,slot∈[110010,110011,110012,110013,110014,110015] →
    final.indices slot=initial.indices slot ∧
      NLAIndividualMatrixVector.readVector n final.memory (final.indices slot)=
        NLAIndividualMatrixVector.readVector n initial.memory (initial.indices slot)
  metadata : ∀ i : ℕ,15 ≤ i → i ≤ 35 → i≠31 → final.indices i=initial.indices i
  indices : ∀ i : ℕ,90000 ≤ i → (i < 116060 ∨ 116093 ≤ i) →
    (i < 126000 ∨ 126200 ≤ i) → final.indices i=initial.indices i
  reals : ∀ i : ℕ,83 ≤ i → (i < 126000 ∨ 126200 ≤ i) → final.registers i=initial.registers i
  memory : ∀ a : ℕ,a < initial.indices 31 ∨ peak n (initial.indices 31) ≤ a →
    final.memory a=initial.memory a

end NLARootFirstIndividualPencil
end
