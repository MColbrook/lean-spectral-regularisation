module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorInitializationProgramWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

/-! Actual saved original metadata, concrete working pointers and zero
arena of the thin-factor initializer. Every fact is an output obligation;
the raw full factor receives none of these records as an input oracle. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorInitializationData
open DeterministicSpectralRegularisation
open NLALocalIterationLowNumeratorInitializationProgram
open NLALocalIterationLowNumeratorLayout

def SavedIndex (i : ℕ) : Prop :=
  i∈[119000,119001,119010,119031,119045] ∨
  (119093 <= i ∧ i <= 119100) ∨ (119119 <= i ∧ i <= 119135) ∨ (119160 <= i ∧ i <= 119192)

def LayoutIndex (i : ℕ) : Prop :=
  (119002 <= i ∧ i <= 119008) ∨ i=119013 ∨ (119020 <= i ∧ i <= 119030) ∨
    (119032 <= i ∧ i <= 119041) ∨ i=119102

structure Saved (initial s : MachineState) : Prop where
  rows : s.indices 119000=initial.indices 0
  width : s.indices 119001=initial.indices 1
  source : s.indices 119010=initial.indices 15
  old_frontier : s.indices 119031=initial.indices 31
  bits : s.indices 119045=initial.indices 4500
  zero : s.indices 119093=0
  one : s.indices 119094=1
  two : s.indices 119095=2
  four : s.indices 119096=4
  twelve : s.indices 119097=12
  twenty : s.indices 119098=20
  sixteen : s.indices 119099=16
  oneTwentyEight : s.indices 119100=128
  metadata : ∀ i,19 <= i → i <= 35 → s.indices (119119+(i-19))=initial.indices i
  conjugate_shadow : ∀ i,116060 <= i → i <= 116092 →
    s.indices (119160+(i-116060))=initial.indices i

structure Counters (j q : ℕ) (s : MachineState) : Prop where
  column : s.indices 119016=j
  active : s.indices 119018=q

structure Layout (d r F : ℕ) (s : MachineState) : Prop where
  dr : s.indices 119002=d*r
  square : s.indices 119003=r*r
  twiceDR : s.indices 119004=2*(d*r)
  twiceSquare : s.indices 119005=2*(r*r)
  twiceRows : s.indices 119006=2*d
  twiceWidth : s.indices 119007=2*r
  fourRows : s.indices 119008=4*d
  output_reserve : s.indices 119013=reserve d r F
  basis_star : s.indices 119020=basisStar d r F
  coefficient_star : s.indices 119021=coefficientStar d r F
  norms : s.indices 119022=NLALocalIterationLowNumeratorLayout.norms d r F
  input : s.indices 119023=NLALocalIterationLowNumeratorLayout.input d r F
  projection : s.indices 119024=NLALocalIterationLowNumeratorLayout.projection d r F
  transpose_buffer : s.indices 119025=transposeBuffer d r F
  basis_plain : s.indices 119026=basisPlain d r F
  sum_vector : s.indices 119027=sumVector d r F
  residual : s.indices 119028=NLALocalIterationLowNumeratorLayout.residual d r F
  normalized : s.indices 119029=NLALocalIterationLowNumeratorLayout.normalized d r F
  normalized_star : s.indices 119030=normalizedStar d r F
  coefficient_temp_star : s.indices 119032=coefficientTempStar d r F
  square_adj_buffer : s.indices 119033=squareAdjBuffer d r F
  coefficient_plain : s.indices 119034=coefficientPlain d r F
  compact_basis_star : s.indices 119035=compactBasisStar d r F
  compact_coefficients : s.indices 119036=compactCoefficients d r F
  compact_norms : s.indices 119037=compactNorms d r F
  final_adj_buffer : s.indices 119038=finalAdjBuffer d r F
  final_basis : s.indices 119040=finalBasis d r F
  workspace_end : s.indices 119041=workspaceEnd d r F
  frontier : s.indices 119039=F+arenaWords d r
  arena_count : s.indices 119102=arenaWords d r

structure Initialized (initial final : MachineState) : Prop where
  saved : Saved initial final
  layout : Layout (initial.indices 0) (initial.indices 1) (initial.indices 31) final
  counters : Counters 0 0 final
  zero : ∀ a : ℕ,initial.indices 31 <= a →
    a < initial.indices 31+arenaWords (initial.indices 0) (initial.indices 1) → final.memory a=0
  memory : ∀ a : ℕ,a < initial.indices 31 ∨
    initial.indices 31+arenaWords (initial.indices 0) (initial.indices 1) <= a →
      final.memory a=initial.memory a
  indices : ∀ i,59700 <= i → (i < 119000 ∨ 119200 <= i) → final.indices i=initial.indices i
  registers : ∀ i,83 <= i → final.registers i=initial.registers i

end NLALocalIterationLowNumeratorInitializationData
end
