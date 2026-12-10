module

public import SpectralRegularisation.Implementation.LocalIterationLowProjectionScaleProgramWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentGeometryWork

@[expose] public section

/-! Internal projection-normalization boundary. The nonnegative real flags
must be produced as actual column squared sums by the full factor caller;
they are not an extra premise of the reviewed raw thin-factor endpoint. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowProjectionScaleData
open DeterministicSpectralRegularisation NLAPolynomialDegree

def Outside (i : ℕ) : Prop := 59700 <= i ∧ (i < 119070 ∨ 119093 <= i)
def Protected (i : ℕ) : Prop :=
  (119070 <= i ∧ i <= 119073) ∨ (119090 <= i ∧ i <= 119092)

structure Inputs (count norms P : ℕ) (s : MachineState) : Prop where
  count_eq : s.indices 119070=count
  norms_eq : s.indices 119071=norms
  source_eq : s.indices 119072=P

structure Cache (count norms P t : ℕ) (s : MachineState) : Prop extends Inputs count norms P s where
  counter : s.indices 119073=t
  zero : s.indices 119090=0
  one : s.indices 119091=1
  two : s.indices 119092=2

structure RowResult (norms P t : ℕ) (before after : MachineState) : Prop where
  word : readComplex after.memory P t=
    readComplex before.memory P t/((before.memory (norms+t):ℝ):ℂ)
  memory : ∀ a : ℕ,a < P+2*t ∨ P+2*t+2 <= a → after.memory a=before.memory a
  protected_indices : ∀ i,Protected i → after.indices i=before.indices i
  indices : ∀ i,Outside i → after.indices i=before.indices i
  registers : ∀ i,83 <= i → after.registers i=before.registers i

structure Prefix (count norms P e : ℕ) (initial s : MachineState) : Prop where
  words : ∀ k : Fin count,k.val < e → readComplex s.memory P k.val=
    readComplex initial.memory P k.val/((initial.memory (norms+k.val):ℝ):ℂ)
  memory : ∀ a : ℕ,a < P ∨ P+2*e <= a → s.memory a=initial.memory a
  indices : ∀ i,Outside i → s.indices i=initial.indices i
  registers : ∀ i,83 <= i → s.registers i=initial.registers i

structure Result (count norms P : ℕ) (initial final : MachineState) : Prop where
  words : ∀ k : Fin count,readComplex final.memory P k.val=
    readComplex initial.memory P k.val/((initial.memory (norms+k.val):ℝ):ℂ)
  memory : ∀ a : ℕ,a < P ∨ P+2*count <= a → final.memory a=initial.memory a
  indices : ∀ i,Outside i → final.indices i=initial.indices i
  registers : ∀ i,83 <= i → final.registers i=initial.registers i
  inputs : Inputs count norms P final

end NLALocalIterationLowProjectionScaleData
end
