module

public import SpectralRegularisation.Implementation.RootSeedNormalizedStrongWork
public import SpectralRegularisation.Implementation.RootInitialPhasePolicyWork
public import SpectralRegularisation.Implementation.RootPhaseParametersExecutionWork
public import SpectralRegularisation.Implementation.RootPaperDyadicRadiusExecutionWork
public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsEndpointWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorEndpointWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialParametersWork

@[expose] public section

/-! Source-first proposed contract: the manuscript's ORIGINAL first selection.
The code stops at dispatch; it does not execute a selected update or an old-pole
initializer. In particular the old-pole batch-reference auxiliary is absent.
All seed/norm/gap/statistics/radius/parameter data are internally produced from
literal n,A,delta input, never supplied as machine certificates or callbacks.

The terminal n<2^20 branch returns only when EVERY index meets Qterm. Its
phase-helper m=1 is retained but is not used as the terminal violation count.
The accelerated branch tests bad<=m BEFORE testing W>=n. The exact quadratic
Euclidean reference selector is reused honestly, not called the fast batch
nearest-l1 producer. Private Nat and REAL120000..120199 are reserved here.
Reused proofs keep their attribution and zero repeated proof credit. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralFirstSelection
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLANaturalIndexCode NLAMatrixMemoryRefinement
open scoped BigOperators Matrix.Norms.L2Operator

def cacheMap : List (ℕ×ℕ) := [
  (120000,0),(120001,91086),(120002,91088),(120003,91089),
  (120004,91081),(120005,31),(120006,107700),(120007,107710),
  (120008,91010),(120009,107800)]

def cacheAssignments : List Assignment := [
  .literal 120090 0,.literal 120091 1,.literal 120092 2]++
  cacheMap.map (fun x=>.add x.1 x.2 120090)++[
  .add 15 120002 120090,.add 16 120003 120090]

/- Both guarded divisions use the actual positive radius produced earlier.
The threshold block executes ten instructions on either branch. -/
def thresholdProgram : Program := [
  .indexToReal 120000 0 1,.literal 120001 33554432 2,
  .literal 120002 4096 3,.mul 120020 120000 120001 4,
  .div 120020 120020 106180 5,.div 120021 120002 106180 6,
  .copy 114000 106180 7,.indexBranchLT 107800 120092 8 10,
  .copy 114001 120020 9,.indexAdd 114004 107700 120090 12,
  .copy 114001 120021 11,.indexLiteral 114004 0 12,.halt]

def selectorAssignments : List Assignment := [
  .add 114001 120004 120090,.add 114002 15 120090,
  .add 114003 16 120090,.add 120010 15 120090,
  .add 120011 16 120090,.add 120012 17 120090,
  .add 120013 31 120090]

/- 0=return,1=individual,2=batch,3=terminal direction dispatch.
The accelerated raw selector already implements return-before-individual.
The terminal decision tests bad<1, which is exactly bad=0. -/
def decisionProgram : Program := [
  .indexBranchLT 107800 120092 1 2,.indexAdd 120190 114016 120090 5,
  .indexBranchLT 114013 120091 3 4,.indexLiteral 120190 0 5,
  .indexLiteral 120190 3 5,.halt]

def sources (seedProgram : Program) : List Program := [
  NLARootSeedNormalizedProgram.normalizedSeedProgram seedProgram,
  NLARootInitialPhasePolicy.policyProgram,
  NLARootPhaseParametersProgram.phaseProgram,NLARootPaperDyadicRadius.radiusProgram,
  NLANaturalIndexCode.program cacheAssignments,thresholdProgram,
  NLALocalIterationCandidateStatisticsProgram.statisticsProgram,
  NLANaturalIndexCode.program selectorAssignments,
  NLAIndividualReferenceSelectorProgram.selectorProgram,decisionProgram]

def size (seedProgram : Program) : ℕ := ((sources seedProgram).map List.length).sum

def program (seedProgram : Program) : Program :=
  chainCode (sources seedProgram) 0 (size seedProgram)++[.halt]

def matrix (n : ℕ) (s : MachineState) (cached : ℕ) : CMatrix n :=
  readMatrix s.memory (s.indices cached) n

def nodes (n : ℕ) (s : MachineState) : Fin n→ℂ :=
  fun i=>NLAPolynomialDegree.readComplex s.memory (s.indices 120004) i.val

def columnSquare (n : ℕ) (s : MachineState) (i : Fin n) : ℝ :=
  ∑ k : Fin n,Complex.normSq (matrix n s 120002 k i)

def rowSquare (n : ℕ) (s : MachineState) (i : Fin n) : ℝ :=
  ∑ k : Fin n,Complex.normSq (matrix n s 120003 i k)

def extraClock (n L : ℕ) : ℕ :=
  10000*(n+1)+200*(L+1)+1000*(n+1)^2+
    1000*((n+1)^2+(n+1)*(2048*n*L+3))+48

/- This is the exact CURRENT matrix/eigensystem before any rank-one update.
The ordinary rows are the inverse basis W, with W*X=1. No extra conjugation
is applied to those rows. All statements are about actual physical words. -/
structure Reference (n : ℕ) (A : CMatrix n) (delta : ℝ)
    (p : NLARootLocalStagePotential.Parameters) (s : MachineState) : Prop where
  dimension : s.indices 0=n
  b_span : s.indices 120001+2*(n*n) ≤ s.indices 31
  x_span : s.indices 120002+2*(n*n) ≤ s.indices 31
  w_span : s.indices 120003+2*(n*n) ≤ s.indices 31
  nodes_span : s.indices 120004+2*n ≤ s.indices 31
  inverse : matrix n s 120002*matrix n s 120003=1 ∧
    matrix n s 120003*matrix n s 120002=1
  diagonalization : matrix n s 120001=
    matrix n s 120002*Matrix.diagonal (nodes n s)*matrix n s 120003
  error : ‖matrix n s 120001-A‖ < delta/4
  norm : ‖matrix n s 120001‖ ≤ 2
  simple : (matrix n s 120001).charpoly.Separable
  gap : delta/(8*(n:ℝ)) ≤ spectralGap (matrix n s 120001)
  node_gap : ∀ i j : Fin n,i≠j → delta/(8*(n:ℝ)) ≤ ‖nodes n s i-nodes n s j‖
  node_norm : ∀ i : Fin n,‖nodes n s i‖ ≤ 2
  injective : Function.Injective (nodes n s)
  inverse_node_gap : ∀ i j : Fin n,i≠j →
    ‖nodes n s i-nodes n s j‖⁻¹ ≤ NLARootLocalStagePotential.H p
  condition : ‖matrix n s 120002‖*‖matrix n s 120003‖ ≤ NLARootLocalStagePotential.H p
  individual : ‖matrix n s 120002‖ ≤ NLARootLocalStagePotential.H p ∧
    ‖matrix n s 120003‖ ≤ NLARootLocalStagePotential.H p
  column_window : ∀ i : Fin n,
    (1/2:ℝ) ≤ ‖NLARootSeedPhysicalGramVector.matrixColumn n (s.indices 120002) s.memory i‖ ∧
    ‖NLARootSeedPhysicalGramVector.matrixColumn n (s.indices 120002) s.memory i‖ ≤ 1
  envelope : (100:ℝ) ≤ NLARootLocalStagePotential.H p ∧ (n:ℝ)^4 ≤ NLARootLocalStagePotential.H p

/- History is produced at intermediate snapshots; it deliberately does not
assert the complete Strong certificate on the final scratch-modified state.
The same actual seed, phase, radius, statistics and selector conclusions are
retained. They are output witnesses of the literal-input theorem. -/
def History (n : ℕ) (A : CMatrix n) (delta : ℝ)
    (seedProgram : Program) (final : MachineState) (normalizedTicks totalTicks : ℕ) : Prop :=
  ∃ (seed normalized phase radius threshold statistics selectorInitial selected : MachineState)
      (a tp tr ts tq td : ℕ),
    execute seedProgram a (initialState n A delta)=some seed ∧
    execute (NLARootSeedNormalizedProgram.normalizedSeedProgram seedProgram)
      normalizedTicks (initialState n A delta)=some normalized ∧
    Halted (NLARootSeedNormalizedProgram.normalizedSeedProgram seedProgram) normalized ∧
    NLARootSeedNormalizedStrong.Certificate
      (NLARootSeedLiteralPrefix.literalInput n A delta) seed normalized ∧
    execute NLARootPhaseParametersProgram.phaseProgram tp
      {NLARootInitialPhasePolicy.policyState {normalized with pc:=0} with pc:=0}=some phase ∧
    NLARootPhaseParameters.Result
      {NLARootInitialPhasePolicy.policyState {normalized with pc:=0} with pc:=0} phase ∧
    execute NLARootPaperDyadicRadius.radiusProgram tr {phase with pc:=0}=some radius ∧
    NLARootPaperDyadicRadius.Result {phase with pc:=0} radius ∧
    execute thresholdProgram 10
      {NLANaturalIndexCode.run cacheAssignments {radius with pc:=0} with pc:=0}=some threshold ∧
    execute NLALocalIterationCandidateStatisticsProgram.statisticsProgram ts
      {threshold with pc:=0}=some statistics ∧
    NLALocalIterationCandidateStatisticsData.Result {threshold with pc:=0} statistics ∧
    selectorInitial={NLANaturalIndexCode.run selectorAssignments {statistics with pc:=0} with pc:=0} ∧
    execute NLAIndividualReferenceSelectorProgram.selectorProgram tq selectorInitial=some selected ∧
    Halted NLAIndividualReferenceSelectorProgram.selectorProgram selected ∧
    execute decisionProgram td {selected with pc:=0}=some {final with pc:=5} ∧ td ≤ 3 ∧
    tp ≤ 10000*(n+1) ∧ tr=4*radius.indices 107701+16 ∧ tr ≤ 200*(final.indices 91010+1) ∧
    ts ≤ 1000*(n+1)^2 ∧
    tq ≤ 1000*((n+1)^2+(n+1)*(NLAIndividualReferenceSelector.depth selectorInitial+1)) ∧
    (∀ a : ℕ,a<normalized.indices 31 → final.memory a=normalized.memory a) ∧
    final.indices 120000=n ∧
    final.indices 120001=normalized.indices 91086 ∧
    final.indices 120002=normalized.indices 91088 ∧
    final.indices 120003=normalized.indices 91089 ∧
    final.indices 120004=normalized.indices 91081 ∧
    final.indices 120005=normalized.indices 31 ∧
    final.indices 31=normalized.indices 31+2*(n*n)+13*n+
      NLAIndividualReferenceSelector.depth selectorInitial ∧
    (∀ i : ℕ,47200 ≤ i → (i<59000 ∨ 59106 ≤ i) →
      (i<107700 ∨ 108000 ≤ i) → (i<113600 ∨ 113700 ≤ i) →
      (i<114001 ∨ 114005 ≤ i) → (i<114010 ∨ 114017 ≤ i) →
      (i<114100 ∨ 115000 ≤ i) → (i<120000 ∨ 120200 ≤ i) →
      final.indices i=normalized.indices i) ∧
    (∀ i : ℕ,67 ≤ i → (i<106180 ∨ 106190 ≤ i) →
      i≠114000 → i≠114001 → (i<120000 ∨ 120200 ≤ i) →
      final.registers i=normalized.registers i) ∧
    totalTicks=normalizedTicks+tp+tr+ts+tq+45+td

structure Result (n : ℕ) (A : CMatrix n) (delta : ℝ) (seedProgram : Program)
    (p : NLARootLocalStagePotential.Parameters) (s : MachineState) : Prop where
  parameter_n : p.n=n
  parameter_depth : p.depth=0
  parameter_delta : p.delta=delta
  parameter_L : p.L=s.indices 91010
  parameter_radius : p.radius=s.registers 106180
  saved_delta : s.registers 90000=delta
  helper_depth : s.indices 107800=NLARootInitialPhasePolicy.initialDepth n
  m_value : s.indices 107700=NLARootLocalStagePotential.paperM n 0
  k_value : s.indices 107710=NLARootLocalStagePotential.paperK n
  largest_radius : ∀ j : ℤ,
    ((2:ℝ)^j)^2 ≤ delta^2*(NLARootLocalStagePotential.paperM n 0:ℝ)/
      ((2:ℝ)^40*(n:ℝ)^2*(p.L:ℝ)) → (2:ℝ)^j ≤ p.radius
  reference : Reference n A delta p s
  history : ∃ a b,History n A delta seedProgram s a b
  selector_nodes : s.indices 114001=s.indices 120004
  selector_alpha : s.indices 114002=s.indices 120010
  selector_beta : s.indices 114003=s.indices 120011
  selector_radius : s.registers 114000=p.radius
  threshold : s.registers 114001=
    if n<1048576 then NLARootLocalStagePotential.Qterm p else NLARootLocalStagePotential.Q p
  allowed_bad : s.indices 114004=if n<1048576 then 0 else s.indices 107700
  statistics_spans : s.indices 120010+2*n ≤ s.indices 31 ∧
    s.indices 120011+2*n ≤ s.indices 31 ∧ s.indices 120012+2*n ≤ s.indices 31
  statistics_words : ∀ i : Fin n,
    NLAPolynomialDegree.readComplex s.memory (s.indices 120010) i.val=(columnSquare n s i:ℂ) ∧
    NLAPolynomialDegree.readComplex s.memory (s.indices 120011) i.val=(rowSquare n s i:ℂ) ∧
    NLAPolynomialDegree.readComplex s.memory (s.indices 120012) i.val=1
  gap_positive : ∀ i : Fin n,0 < NLAIndividualReferenceSelector.gapSq n s.memory (s.indices 120004) i.val
  score : ∀ i : Fin n,NLAIndividualReferenceSelector.score s i.val=
    columnSquare n s i*rowSquare n s i/
      NLAIndividualReferenceSelector.gapSq n s.memory (s.indices 120004) i.val
  selector_words : ∀ i : Fin n,
    NLAPolynomialDegree.readComplex s.memory (s.indices 114010) i.val=
      (NLAIndividualReferenceSelector.gapSq n s.memory (s.indices 120004) i.val:ℂ) ∧
    NLAPolynomialDegree.readComplex s.memory (s.indices 114011) i.val=
      (NLAIndividualReferenceSelector.score s i.val:ℂ) ∧
    s.memory (s.indices 114012+i.val)=(NLAIndividualReferenceSelector.weight s i.val:ℝ)
  bad : s.indices 114013=NLAIndividualReferenceSelector.badCount s
  total : s.indices 114014=NLAIndividualReferenceSelector.totalWeight s
  selected_index : s.indices 114015<n ∧
    (∀ i : ℕ,i<n → NLAIndividualReferenceSelector.weight s i ≤
      NLAIndividualReferenceSelector.weight s (s.indices 114015)) ∧
    (∀ i : ℕ,i<s.indices 114015 → NLAIndividualReferenceSelector.weight s i <
      NLAIndividualReferenceSelector.weight s (s.indices 114015))
  activation : ∀ i : Fin n,NLAIndividualReferenceSelector.active s i.val →
    4 ≤ NLAIndividualReferenceSelector.weight s i.val ∧
    (4:ℝ)^NLAIndividualReferenceSelector.weight s i.val ≤ NLAIndividualReferenceSelector.ratioSq s i.val ∧
    NLAIndividualReferenceSelector.ratioSq s i.val < (4:ℝ)^(NLAIndividualReferenceSelector.weight s i.val+1)
  inactive : ∀ i : Fin n,¬NLAIndividualReferenceSelector.active s i.val →
    NLAIndividualReferenceSelector.weight s i.val=0
  raw_flag : s.indices 114016=
    if NLAIndividualReferenceSelector.badCount s ≤ s.indices 114004 then 0
    else if n ≤ NLAIndividualReferenceSelector.totalWeight s then 1 else 2
  flag : s.indices 120190=
    if n<1048576 then (if NLAIndividualReferenceSelector.badCount s=0 then 0 else 3)
    else if NLAIndividualReferenceSelector.badCount s ≤ s.indices 107700 then 0
    else if n ≤ NLAIndividualReferenceSelector.totalWeight s then 1 else 2
  terminal_return : n<1048576 → s.indices 120190=0 →
    ∀ i : Fin n,NLAIndividualReferenceSelector.score s i.val ≤ (NLARootLocalStagePotential.Qterm p)^2
  accelerated_return : 1048576 ≤ n → s.indices 120190=0 →
    NLAIndividualReferenceSelector.badCount s ≤ NLARootLocalStagePotential.paperM n 0
  depth_bound : NLAIndividualReferenceSelector.depth s ≤ 2048*n*p.L+2

end NLARootLiteralFirstSelection
end
