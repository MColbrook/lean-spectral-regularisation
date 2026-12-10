module

public import SpectralRegularisation.Implementation.RootOldPoleScaleExecutionWork
public import SpectralRegularisation.Implementation.RootOldPoleEtaMinimumWork
public import SpectralRegularisation.Implementation.RootOldPoleParameterSigmaWork
public import SpectralRegularisation.Implementation.RootSeedFlatVectorRootWork
public import SpectralRegularisation.Implementation.RootOldPoleCoreScalarWork
public import SpectralRegularisation.Implementation.RootOldPoleDirectionProductsRootWork
public import SpectralRegularisation.Implementation.RootOldPoleOuterAllocatedWork
public import SpectralRegularisation.Implementation.RootOldPoleUpdateExecutionWork

@[expose] public section

/-! Source-first boundary proposed to Root before implementation.  One fixed ordinary
program computes every scalar, allocates/normalizes q, computes both ordinary
direction products, allocates their outer product, copies B and performs AXPY.
All stage guards are discharged internally from the raw input conditions.
The rank scheme and complete code are chosen before every input state.
Nat107600..107699 is the macro's private cache; no additional REAL cache is
needed: the precise parameterProgram and sigmaProgram frames retain eta/r.
Existing checked stages are attributed reuse with zero repeated proof credit. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleInitialRuntime
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
  NLAPolynomialDegree NLAVectorProjectionEuclidean Matrix
open scoped Matrix

def arenaEnd (q R n base : ℕ) : ℕ := base+8*(n*n)+10*n+24+3*(R*q*q)

def newMatrixPointer (q R n base : ℕ) : ℕ := base+6*(n*n)+10*n+24+3*(R*q*q)

def flatVector (initial final : MachineState) : EuclideanSpace ℂ (Fin (initial.indices 0)) :=
  vector (initial.indices 0) 1 (final.indices 17) final.memory

def gram (initial final : MachineState) : ℝ := ‖flatVector initial final‖^2

structure Result (q R : ℕ) (initial final : MachineState) : Prop where
  dimension : final.indices 0=initial.indices 0
  width : final.indices 1=1
  nodes_pointer : final.indices 15=initial.indices 91081
  core_pointer : final.indices 16=initial.indices 31+4*initial.indices 0
  core_publication : final.indices 16=final.indices 106160
  right_flat_pointer : final.indices 17=initial.indices 31+2*initial.indices 0
  left_flat_pointer : final.indices 18=final.indices 17
  flat_publication : final.indices 17=final.indices 91092
  right_basis_pointer : final.indices 19=initial.indices 91088
  left_basis_pointer : final.indices 20=initial.indices 91089
  matrix_pointer : final.indices 21=newMatrixPointer q R (initial.indices 0) (initial.indices 31)
  matrix_publication : final.indices 21=final.indices 106400
  frontier : final.indices 31=arenaEnd q R (initial.indices 0) (initial.indices 31)
  bits : final.indices 4500=initial.indices 4500
  metadata : ∀ i,22 ≤ i → i ≤ 35 → i≠31 → final.indices i=initial.indices i
  high_indices : ∀ i,90000 ≤ i → (i < 104000 ∨ 105000 ≤ i) →
    (i < 106000 ∨ 107000 ≤ i) → (i < 107600 ∨ 107700 ≤ i) →
    (i < 91092 ∨ 91097 ≤ i) → final.indices i=initial.indices i
  memory : ∀ a,a < initial.indices 31 ∨ final.indices 31 ≤ a → final.memory a=initial.memory a
  reals : ∀ i,79 ≤ i → (i < 106000 ∨ 107000 ≤ i) → final.registers i=initial.registers i
  incoming_radius : final.registers 106180=initial.registers 106180
  alpha : final.registers 106102=NLARootOldPoleFrobenius.fieldScale
    (readMatrix initial.memory (initial.indices 91088) (initial.indices 0))
  beta : final.registers 106103=NLARootOldPoleFrobenius.fieldScale
    (readMatrix initial.memory (initial.indices 91089) (initial.indices 0))
  eta : final.registers 106175=initial.registers 90000/
    ((2:ℝ)^30*(initial.indices 0:ℝ)^2*(initial.indices 91010:ℝ))
  radius : final.registers 106120=min (initial.registers 106180) (final.registers 106175)
  radius_positive : 0 < final.registers 106120
  radius_le_input : final.registers 106120 ≤ initial.registers 106180
  radius_le_eta : final.registers 106120 ≤ final.registers 106175
  lower_bound : final.registers 106121=NLARootOldPoleParameterExecution.paperG0 initial
  circle_power : final.registers 106122=(8:ℝ)^(initial.indices 0*(initial.indices 0-1))
  sigma : final.registers 106134=NLARootOldPoleDiscriminant.starterScale
    (initial.indices 0) (final.registers 106120) (final.registers 106121)
  scale_positive : 0 < final.registers 106150
  flat_words : ∀ j : Fin (initial.indices 0),
    readComplex final.memory (final.indices 17) j=(1:ℂ)/(final.registers 106150:ℂ)
  flat_real_words : ∀ j : Fin (initial.indices 0),
    final.memory (final.indices 17+2*j)=1/final.registers 106150
  flat_imaginary_words : ∀ j : Fin (initial.indices 0),final.memory (final.indices 17+2*j+1)=0
  norm_window : (8/9:ℝ) ≤ ‖flatVector initial final‖ ∧ ‖flatVector initial final‖ ≤ 1
  gram_formula : gram initial final=(initial.indices 0:ℝ)/(final.registers 106150)^2
  gram_window : (1/4:ℝ) ≤ gram initial final ∧ gram initial final ≤ 1
  core : final.registers 106165=final.registers 106134*final.registers 106102*
    final.registers 106103*(final.registers 106150)^2
  core_words : readComplex final.memory (final.indices 16) 0=(final.registers 106165:ℂ)
  right_direction : NLAIndividualMatrixVector.readVector (initial.indices 0) final.memory (final.indices 91094)=
    readMatrix initial.memory (initial.indices 91088) (initial.indices 0) *ᵥ
      NLAIndividualMatrixVector.readVector (initial.indices 0) final.memory (final.indices 17)
  left_direction : NLAIndividualMatrixVector.readVector (initial.indices 0) final.memory (final.indices 91095)=
    NLAIndividualMatrixVector.readVector (initial.indices 0) final.memory (final.indices 17) ᵥ*
      readMatrix initial.memory (initial.indices 91089) (initial.indices 0)
  matrix : readMatrix final.memory (final.indices 21) (initial.indices 0)=
    readMatrix initial.memory (initial.indices 91086) (initial.indices 0)+
      (final.registers 106165:ℂ) • Matrix.of (fun i j=>
        (readMatrix initial.memory (initial.indices 91088) (initial.indices 0) *ᵥ
          NLAIndividualMatrixVector.readVector (initial.indices 0) final.memory (final.indices 17)) i *
        (NLAIndividualMatrixVector.readVector (initial.indices 0) final.memory (final.indices 17) ᵥ*
          readMatrix initial.memory (initial.indices 91089) (initial.indices 0)) j)

end NLARootOldPoleInitialRuntime
end
