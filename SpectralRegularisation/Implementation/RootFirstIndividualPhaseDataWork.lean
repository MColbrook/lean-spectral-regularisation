module

public import SpectralRegularisation.Implementation.RootFirstIndividualPencilEndpointWork
public import SpectralRegularisation.Implementation.DiscriminantPaddedRuntimeWork

@[expose] public section

/-! Source-first first-individual actual discriminant and weighted phase.
The existing fixed padded discriminant program constructs g from the
actually produced p/q words; no g,successful trace,phase or gain is input.
The static matrix backend is chosen once,before every runtime state.
The first nominal E is exactly zero,so the true penalty coefficient is0.
The selected scalar updates the adjusted direction; nominal F0 stays
separate for the subsequent physical E update,which is not claimed here.

Nat+REAL127000..127199 is private. The original live frontier is restored:
all phase scratch is dead once its selected scalar has been published.
An explicit peak frame records those real writes; no untouched-memory
claim is made above the restored live frontier. All five transfers count. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPhase
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLAExternalUniformMatrixBackend

def cacheMap : List (ℕ×ℕ) :=
  [(127000,0),(127001,1),(127002,2),(127045,4500),(127031,31)]++
    (List.range 21).map (fun k=>(127115+k,15+k))

def initialAssignments : List Assignment :=
  [.literal 127090 0,.literal 127091 1]++
    cacheMap.map (fun x=>.add x.1 x.2 127090)++[
    .add 127010 127000 127091,
    .add 34000 127000 127090,.add 34001 126150 127090,
    .add 34002 126152 127090,.add 34003 127031 127090,
    .add 40400 127010 127090,.add 40401 127010 127090,.add 40402 127000 127090,
    .add 40404 126150 127090,.add 40405 126152 127090,.add 40406 120004 127090,
    .add 40500 127000 127090]

def prepareRealProgram : Program := [
  .copy 127020 20 1,.copy 127021 21 2,.copy 43 106180 3,.halt]

def finishAssignments : List Assignment := [
  .add 127150 1 127090,.add 127151 40519 127090,
  .add 0 127000 127090,.add 1 127001 127090,.add 2 127002 127090,
  .add 4500 127045 127090]++
    (List.range 21).map (fun k=>.add (15+k) (127115+k) 127090)

def finishRealProgram : Program := [
  .copy 127040 4 1,.copy 127041 5 2,.copy 20 127020 3,.copy 21 127021 4,.halt]

def sources (backend : UniformBackend) : List Program := [
  NLANaturalIndexCode.program initialAssignments,prepareRealProgram,
  NLADiscriminantPaddedPrefix.paddedPhaseProgram backend 128,
  NLANaturalIndexCode.program finishAssignments,finishRealProgram]

def size (backend : UniformBackend) : ℕ := ((sources backend).map List.length).sum
def program (backend : UniformBackend) : Program := chainCode (sources backend) 0 (size backend)++[.halt]

def clock (backend : UniformBackend) (n Ab A : ℕ) : ℝ :=
  NLADiscriminantPaddedPrefix.gClock backend n+
    NLAFastComputedPhaseRuntime.costBound 7 Ab A (2*n+1) (n+1) (n+1) n n+89

def peak (n F A : ℕ) : ℕ :=
  max F (NLAFastWeightedPhaseProgram.wholeEnd 128 (2*n+1) A (n+1) (n+1) n (2*n) F)

def point (p : NLARootLocalStagePotential.Parameters) (s : MachineState) :
    NLARootLocalStagePotential.Point p.n :=
  ⟨NLARootLiteralFirstSelection.matrix p.n s 120001,0⟩

def nominal (p : NLARootLocalStagePotential.Parameters) (s : MachineState) : CMatrix p.n :=
  NLARootLocalStagePotential.rowOuter
    (NLAIndividualMatrixVector.readVector p.n s.memory (s.indices 110010))
    (NLAIndividualMatrixVector.readVector p.n s.memory (s.indices 110011))

structure Result (backend : UniformBackend) (n : ℕ) (A0 : CMatrix n) (delta : ℝ) (seedProgram : Program)
    (p : NLARootLocalStagePotential.Parameters) (selected directions pencilInput initial final : MachineState)
    (directionTicks F Ab A j : ℕ) (z : ℂ) : Prop where
  prior : NLARootFirstIndividualPencil.Result n A0 delta seedProgram p
    selected directions pencilInput initial directionTicks
  dimension : final.indices 0=n
  right_rank : final.indices 1=initial.indices 1
  left_rank : final.indices 2=initial.indices 2
  bits : final.indices 4500=initial.indices 4500
  frontier : final.indices 31=initial.indices 31
  reference : NLARootLiteralFirstSelection.Reference n A0 delta p final
  meanings : NLARootLiteralFirstSelection.SelectorMeaning initial final
  parameters : NLARootLiteralFirstSelection.ParameterWords n delta final p
  selected_index : final.indices 127150=j ∧ j ≤ 2*n
  budget_word : final.indices 127151=Ab
  budgets : 1 ≤ Ab ∧ Ab ≤ 2 ∧ A ≤ 2*Ab
  dyadic : (∃ eb : ℕ,Ab=2^eb) ∧ ∃ ea : ℕ,A=2^ea
  arena : initial.indices 31 ≤ F
  scalar : (⟨final.registers 127040,final.registers 127041⟩:ℂ)=(p.radius:ℂ)*z
  phase : NLARootLocalStagePotential.PhaseChoice p (point p initial)
    (NLARootFirstIndividualPencil.F p.n initial) (nominal p initial) Ab 0 z
  coefficient : NLAExponentialWeightCoefficientProgram.coefficientInput final=0
  node_avoidance : ∀ i : Fin n,
    ‖(NLARootFirstIndividualPencil.P n pencilInput).eval
      (NLARootLiteralFirstSelection.nodes n initial i)‖/(65536*(n:ℝ)*(2*(n:ℝ)+64*Ab)) ≤
    ‖(NLARootFirstIndividualPencil.P n pencilInput).eval (NLARootLiteralFirstSelection.nodes n initial i)-
      (⟨final.registers 127040,final.registers 127041⟩:ℂ)*
        (NLARootFirstIndividualPencil.Q n pencilInput).eval (NLARootLiteralFirstSelection.nodes n initial i)‖
  direction_words : ∀ slot : ℕ,slot∈[110010,110011,110012,110013,110014,110015] →
    final.indices slot=initial.indices slot ∧
      NLAIndividualMatrixVector.readVector n final.memory (final.indices slot)=
        NLAIndividualMatrixVector.readVector n initial.memory (initial.indices slot)
  metadata : ∀ i : ℕ,15 ≤ i → i ≤ 35 → final.indices i=initial.indices i
  indices : ∀ i : ℕ,90000 ≤ i → (i < 127000 ∨ 127200 ≤ i) → final.indices i=initial.indices i
  reals : ∀ i : ℕ,73 ≤ i → (i < 127000 ∨ 127200 ≤ i) → final.registers i=initial.registers i
  memory : ∀ a : ℕ,a < initial.indices 31 ∨ peak n F A ≤ a → final.memory a=initial.memory a

end NLARootFirstIndividualPhase
end
