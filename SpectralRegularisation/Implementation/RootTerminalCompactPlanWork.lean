module

public import SpectralRegularisation.Implementation.RootTerminalCompactCopyWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace NLARootTerminalCompact
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def squareWords (n : ℕ) := 2*n*n
def vectorWords (n : ℕ) := 2*n
def compactEnd (n : ℕ) := 4*squareWords n+vectorWords n
def preparePlan : List Assignment := [
  .literal 149001 0,.add 149000 0 149001,.add 149003 0 0,.mul 149002 149003 0,
  .add 149005 149002 149001,.add 149006 149002 149002,.add 149007 149006 149002,
  .add 149008 149007 149003,.add 149009 149008 149002,.add 149020 31 149009,
  .add 149021 149020 149005,.add 149022 149020 149006,.add 149023 149020 149007,.add 149024 149020 149008]

def plan : List CopySlots := [
  ⟨149002,118000,149020⟩,⟨149002,120002,149021⟩,⟨149002,120003,149022⟩,
  ⟨149003,120004,149023⟩,⟨149002,120001,149024⟩,⟨149009,149020,149001⟩]

structure PlanWords (n front : ℕ) (i : ℕ→ℕ) : Prop where
  dimension : i 149000=n
  zero : i 149001=0
  square : i 149002=squareWords n
  vector : i 149003=vectorWords n
  xlo : i 149005=squareWords n
  wlo : i 149006=2*squareWords n
  llo : i 149007=3*squareWords n
  blo : i 149008=3*squareWords n+vectorWords n
  total : i 149009=compactEnd n
  elo : i 149020=front+compactEnd n
  xhi : i 149021=front+compactEnd n+squareWords n
  whi : i 149022=front+compactEnd n+2*squareWords n
  lhi : i 149023=front+compactEnd n+3*squareWords n
  bhi : i 149024=front+compactEnd n+(3*squareWords n+vectorWords n)

theorem prepare_plan_words (s : MachineState) :
    PlanWords (s.indices 0) (s.indices 31) (run preparePlan s).indices := by
  constructor <;> simp [preparePlan,run,applyAssignment,destination,value,squareWords,vectorWords,compactEnd] <;> ring_nf <;> simp

def publishPlan : List Assignment := [
  .add 0 149000 149001,.add 118000 149001 149001,.add 120002 149005 149001,
  .add 120003 149006 149001,.add 120004 149007 149001,.add 120001 149008 149001,.add 31 149009 149001]

theorem publish_plan_words (s : MachineState) (n front : ℕ) (h : PlanWords n front s.indices) :
    let a:=run publishPlan s
    a.indices 0=n ∧ a.indices 118000=0 ∧ a.indices 120002=squareWords n ∧ a.indices 120003=2*squareWords n ∧
    a.indices 120004=3*squareWords n ∧ a.indices 120001=3*squareWords n+vectorWords n ∧
    a.indices 31=compactEnd n := by
  intro a
  simp [a,publishPlan,run,applyAssignment,destination,value,h.dimension,h.zero,h.xlo,h.wlo,h.llo,h.blo,h.total]
#print axioms prepare_plan_words
#print axioms publish_plan_words
end NLARootTerminalCompact
end

