module

public import SpectralRegularisation.Implementation.SourceGramThinRootWork
public import SpectralRegularisation.Implementation.SourceRowStackRootWork
public import SpectralRegularisation.Implementation.SourceWordNegationCallerWork
public import SpectralRegularisation.Implementation.SourceAuxiliaryTablesRootWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLASourceGramLayout
open DeterministicSpectralRegularisation NLANaturalIndexCode

/-- Computed permanent destinations. Intermediates not yet filled may be
used by an earlier subroutine's scratch; each later call protects the already
filled prefix. No maximum-address bound or allocator instruction is assumed. -/
def base (n w y u v anchor : ℕ) : ℕ :=
  (y+2*n*n)+(u+2*n*w)+(v+2*n*w)+(anchor+2*n*n)+1
def leftNodes (n w y u v anchor : ℕ) : ℕ := base n w y u v anchor
def rightNodes (n w y u v anchor : ℕ) : ℕ := leftNodes n w y u v anchor+2*n
def adjointY (n w y u v anchor : ℕ) : ℕ := rightNodes n w y u v anchor+2*n
def adjointU (n w y u v anchor : ℕ) : ℕ := adjointY n w y u v anchor+2*n*n
def thinProduct (n w y u v anchor : ℕ) : ℕ := adjointU n w y u v anchor+2*n*w
def negativeV (n w y u v anchor : ℕ) : ℕ := thinProduct n w y u v anchor+2*n*w
def stacked (n w y u v anchor : ℕ) : ℕ := negativeV n w y u v anchor+2*n*w
def generatorLeft (n w y u v anchor : ℕ) : ℕ := stacked n w y u v anchor+4*n*w
def generatorRight (n w y u v anchor : ℕ) : ℕ := generatorLeft n w y u v anchor+4*n*w
def negativeAdjointV (n w y u v anchor : ℕ) : ℕ := generatorRight n w y u v anchor+4*n*w
def gram (n w y u v anchor : ℕ) : ℕ := negativeAdjointV n w y u v anchor+2*n*w

structure Inputs (n w y u v anchor : ℕ) (s : MachineState) : Prop where
  order : s.indices 8000=n
  width : s.indices 8001=w
  y_eq : s.indices 8002=y
  u_eq : s.indices 8003=u
  v_eq : s.indices 8004=v
  anchor_eq : s.indices 8005=anchor

/-- Every destination is assigned once, using only earlier values. -/
def allocationArguments : List Assignment := [
  .literal 8010 0,.literal 8011 2,.literal 8039 1,
  .mul 8030 8000 8000,.mul 8013 8030 8011,
  .mul 8031 8000 8001,.mul 8014 8031 8011,
  .mul 8012 8000 8011,
  .add 8032 8002 8003,.add 8033 8032 8004,.add 8034 8033 8005,
  .add 8035 8034 8013,.add 8036 8035 8013,.add 8037 8036 8014,.add 8038 8037 8014,
  .add 8015 8038 8039,.add 8016 8015 8010,.add 8017 8016 8012,
  .add 8018 8017 8012,.add 8019 8018 8013,.add 8020 8019 8014,
  .add 8021 8020 8014,.add 8022 8021 8014,
  .add 8040 8022 8014,.add 8023 8040 8014,
  .add 8041 8023 8014,.add 8024 8041 8014,
  .add 8042 8024 8014,.add 8025 8042 8014,
  .add 8026 8025 8014,.add 8027 8001 8001]

theorem allocation_safe : NLANaturalIndexSSA.Safe allocationArguments := by decide

theorem raw_ends (n w y u v anchor : ℕ) :
    y+2*n*n ≤ base n w y u v anchor ∧ u+2*n*w ≤ base n w y u v anchor ∧
      v+2*n*w ≤ base n w y u v anchor ∧ anchor+2*n*n ≤ base n w y u v anchor := by
  dsimp [base]
  omega

theorem permanent_order (n w y u v anchor : ℕ) :
    leftNodes n w y u v anchor+2*n=rightNodes n w y u v anchor ∧
    rightNodes n w y u v anchor+2*n=adjointY n w y u v anchor ∧
    adjointY n w y u v anchor+2*n*n=adjointU n w y u v anchor ∧
    adjointU n w y u v anchor+2*n*w=thinProduct n w y u v anchor ∧
    thinProduct n w y u v anchor+2*w*n=negativeV n w y u v anchor ∧
    negativeV n w y u v anchor+2*w*n=stacked n w y u v anchor ∧
    stacked n w y u v anchor+2*(w+w)*n=generatorLeft n w y u v anchor ∧
    generatorLeft n w y u v anchor+2*n*(w+w)=generatorRight n w y u v anchor ∧
    generatorRight n w y u v anchor+2*(w+w)*n=negativeAdjointV n w y u v anchor ∧
    negativeAdjointV n w y u v anchor+2*n*w=gram n w y u v anchor := by
  dsimp [rightNodes,adjointY,adjointU,thinProduct,negativeV,stacked,
    generatorLeft,generatorRight,negativeAdjointV,gram]
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · rfl
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  · rfl

theorem allocation_preserves_input (s : MachineState) (i : ℕ) (hLo : 8000 ≤ i) (hHi : i ≤ 8005) :
    (run allocationArguments s).indices i=s.indices i := by
  apply run_index_outside
  simp [allocationArguments,destination]
  omega

theorem allocation_high_frame (s : MachineState) (i : ℕ) (hi : 8050 ≤ i) :
    (run allocationArguments s).indices i=s.indices i := by
  apply run_index_outside
  simp [allocationArguments,destination]
  omega

end NLASourceGramLayout
