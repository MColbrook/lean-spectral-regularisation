module

public import SpectralRegularisation.Implementation.SelectedCofactorBatchWordsWork
public import SpectralRegularisation.Implementation.SelectedCofactorBatchDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLASelectedCofactorBatchInvariant
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLASelectedCofactorBatchLayout NLASelectedCofactorBatchData
open NLASelectedCofactorBatchMeaning

def nodeMatrix (k table node : ℕ) (memory : ℕ→ℝ) : CMatrix k :=
  NLAAdjugateMinorAlgebra.matrixWords memory (matrixBase k table node) k

def Certified (column : Bool) (k table output node : ℕ)
    (original memory : ℕ→ℝ) : Prop :=
  0<k → ∃row col : Fin k,maximal (nodeMatrix k table node original).adjugate row col ∧
    (∀i j : Fin k,‖(nodeMatrix k table node original).adjugate i j‖=
      ‖(nodeMatrix k table node original).adjugate row col‖ →
        row.val*k+col.val≤ i.val*k+j.val) ∧
    (∀i : Fin k,readComplex memory output (node*k+i.val)=
      selectedValue column (nodeMatrix k table node original).adjugate row col i)

structure Invariant (column : Bool) (k count table output done : ℕ)
    (original s : MachineState) : Prop where
  ready : Ready k count table output done s
  completed : ∀node,node<done → Certified column k table output node original.memory s.memory
  memory : ∀x,x<output ∨ finalEnd count k output≤ x → s.memory x=original.memory x
  indices : ∀i,56100 ≤ i → s.indices i=original.indices i
  reals : ∀i,41 ≤ i → s.registers i=original.registers i

theorem transfer (column : Bool) (k count table output done : ℕ)
    (original s t : MachineState) (h : Invariant column k count table output done original s)
    (hReady : Ready k count table output done t) (hm : t.memory=s.memory)
    (hi : ∀i,56100 ≤ i → t.indices i=s.indices i)
    (hr : ∀i,41 ≤ i → t.registers i=s.registers i) :
    Invariant column k count table output done original t := by
  refine ⟨hReady,?_,?_,?_,?_⟩
  · intro node hn
    simpa only [hm] using h.completed node hn
  · intro x hx
    exact (congrFun hm x).trans (h.memory x hx)
  · intro i hri
    exact (hi i hri).trans (h.indices i hri)
  · intro i hri
    exact (hr i hri).trans (h.reals i hri)

theorem at_pc (column : Bool) (k count table output done pc : ℕ)
    (original s : MachineState) (h : Invariant column k count table output done original s) :
    Invariant column k count table output done original {s with pc:=pc} :=
  transfer column k count table output done original s _ h
    (ready_at_pc k count table output done pc s h.ready) rfl (fun _ _=>rfl) (fun _ _=>rfl)

theorem initial (column : Bool) (k count table output : ℕ)
    (original s : MachineState) (hReady : Ready k count table output 0 s)
    (hm : s.memory=original.memory)
    (hi : ∀i,56100 ≤ i → s.indices i=original.indices i)
    (hr : ∀i,41 ≤ i → s.registers i=original.registers i) :
    Invariant column k count table output 0 original s := by
  refine ⟨hReady,?_,?_,hi,hr⟩
  · intro node hn
    omega
  · intro x hx
    exact congrFun hm x

end NLASelectedCofactorBatchInvariant
