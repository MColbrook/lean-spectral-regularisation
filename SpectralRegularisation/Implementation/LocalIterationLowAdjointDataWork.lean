module

public import SpectralRegularisation.Implementation.LocalIterationLowAdjointProgramWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentGeometryWork

@[expose] public section

/-! Internal linear rectangular adjoint boundary. The one-column gather
has destination stride1, so its entire coarse target block is contiguous.
Temporary existing116060..116092 scratch is explicit and must be saved
and restored by the complete factor producer before its public return. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowAdjointData
open DeterministicSpectralRegularisation NLAPolynomialDegree

def Outside (i : ℕ) : Prop :=
  59700 <= i ∧ (i < 116060 ∨ 116093 <= i) ∧ (i < 119050 ∨ 119093 <= i)

def Protected (i : ℕ) : Prop :=
  (119050 <= i ∧ i <= 119055) ∨ (119090 <= i ∧ i <= 119092)

structure Inputs (rows cols S T D : ℕ) (s : MachineState) : Prop where
  rows : s.indices 119050=rows
  cols : s.indices 119051=cols
  source : s.indices 119052=S
  buffer : s.indices 119053=T
  output : s.indices 119054=D

structure Cache (rows cols S T D t : ℕ) (s : MachineState) : Prop extends Inputs rows cols S T D s where
  counter : s.indices 119055=t
  zero : s.indices 119090=0
  one : s.indices 119091=1
  two : s.indices 119092=2

structure RowResult (rows cols S T D t : ℕ) (before after : MachineState) : Prop where
  words : ∀ j : Fin rows,readComplex after.memory D (t*rows+j.val)=
    star (readComplex before.memory S (j.val*cols+t))
  memory : ∀ a : ℕ,(a < T ∨ T+2*rows <= a) →
    (a < D+2*(t*rows) ∨ D+2*(t*rows)+2*rows <= a) → after.memory a=before.memory a
  protected_indices : ∀ i,Protected i → after.indices i=before.indices i
  indices : ∀ i,Outside i → after.indices i=before.indices i
  registers : ∀ i,83 <= i → after.registers i=before.registers i

structure Prefix (rows cols S T D e : ℕ) (initial s : MachineState) : Prop where
  words : ∀ i : Fin cols,i.val < e → ∀ j : Fin rows,
    readComplex s.memory D (i.val*rows+j.val)=star (readComplex initial.memory S (j.val*cols+i.val))
  memory : ∀ a : ℕ,(a < T ∨ T+2*rows <= a) → (a < D ∨ D+2*(rows*cols) <= a) →
    s.memory a=initial.memory a
  indices : ∀ i,Outside i → s.indices i=initial.indices i
  registers : ∀ i,83 <= i → s.registers i=initial.registers i

structure Result (rows cols S T D : ℕ) (initial final : MachineState) : Prop where
  words : ∀ i : Fin cols,∀ j : Fin rows,
    readComplex final.memory D (i.val*rows+j.val)=star (readComplex initial.memory S (j.val*cols+i.val))
  memory : ∀ a : ℕ,(a < T ∨ T+2*rows <= a) → (a < D ∨ D+2*(rows*cols) <= a) →
    final.memory a=initial.memory a
  indices : ∀ i,Outside i → final.indices i=initial.indices i
  registers : ∀ i,83 <= i → final.registers i=initial.registers i
  inputs : Inputs rows cols S T D final

end NLALocalIterationLowAdjointData
end
