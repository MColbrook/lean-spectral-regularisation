module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterControlWork

@[expose] public section

/-! Data and frame contracts for the same-code outer-loop execution proof.
None is an instruction operand or an input promise of the eventual raw root. -/
noncomputable section
namespace NLAPolynomialFullGcdOuterData
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdAlgebra
open NLAPolynomialTransformScalarWriter (TransformWords)
open NLAResultantScalarFactorMachine (word)

structure Finished (f g : Polynomial ℂ) (size : ℕ) (s : MachineState) : Prop where
 first_nonzero : (act (partialTransform 0 f g) f g).1≠0
 first_count : s.indices 15020=(act (partialTransform 0 f g) f g).1.natDegree+1
 first_words : ∀ i < (act (partialTransform 0 f g) f g).1.natDegree+1,
   readComplex s.memory (s.indices 15021) i=(act (partialTransform 0 f g) f g).1.coeff i
 first_before : s.indices 15021+2*s.indices 15020 ≤ s.indices 15004
 matrix_count : s.indices 15005=2*size
 matrix_before : s.indices 15004+8*s.indices 15005 ≤ s.indices 15014
 matrix_words : TransformWords s.memory (s.indices 15004) (s.indices 15005) (partialTransform 0 f g)
 matrix_support : ∀ r < 4,(NLAPolynomialMatrixJoin.entry (partialTransform 0 f g) r).degree <
   (s.indices 15005 : WithBot ℕ)
 weight : word s 64 65=NLAPolynomialResultantPrefix.prefixWeight 0 f g
 flag : s.indices 15022=0
 zero : s.indices 15040=0

structure Window (old new : MachineState) : Prop where
 grows : old.indices 15014 ≤ new.indices 15014
 memory : ∀ x, x < old.indices 15014 ∨ new.indices 15014 ≤ x → new.memory x=old.memory x

structure HighFrame (old new : MachineState) : Prop where
 indices : ∀ i, 15060 ≤ i → new.indices i=old.indices i
 registers : ∀ i, 70 ≤ i → new.registers i=old.registers i

theorem Finished.with_pc {f g : Polynomial ℂ} {size : ℕ} {s : MachineState}
    (h : Finished f g size s) (pc : ℕ) : Finished f g size {s with pc:=pc} := by
  rcases h with ⟨a,b,c,d,e,f1,g1,h1,i,j,k⟩
  exact ⟨a,b,c,d,e,f1,g1,h1,i,j,k⟩

theorem Window.trans {a b c : MachineState} (h : Window a b) (k : Window b c) : Window a c := by
  refine ⟨h.grows.trans k.grows,?_⟩
  intro x hx
  exact (k.memory x (by have :=h.grows;omega)).trans (h.memory x (by have :=k.grows;omega))

theorem HighFrame.trans {a b c : MachineState} (h : HighFrame a b) (k : HighFrame b c) : HighFrame a c :=
  ⟨fun i hi=>(k.indices i hi).trans (h.indices i hi),fun i hi=>(k.registers i hi).trans (h.registers i hi)⟩

theorem Window.pc_update {a b : MachineState} (h : Window a b) (pa pb : ℕ) :
    Window {a with pc:=pa} {b with pc:=pb} := ⟨h.grows,h.memory⟩

theorem HighFrame.pc_update {a b : MachineState} (h : HighFrame a b) (pa pb : ℕ) :
    HighFrame {a with pc:=pa} {b with pc:=pb} := ⟨h.indices,h.registers⟩

theorem Finished.callResult {f g : Polynomial ℂ} {size : ℕ} {s : MachineState}
    (h : Finished f g size s) (power b next : ℕ) :
    Finished f g size (NLAPolynomialFullGcdOuterControl.callResult power b next s) := by
  exact h.with_pc _

theorem Window.callResult {a b : MachineState} (h : Window a b) (power stage next : ℕ) :
    Window a (NLAPolynomialFullGcdOuterControl.callResult power stage next b) := by
  exact ⟨h.grows,h.memory⟩

theorem HighFrame.callResult {a b : MachineState} (h : HighFrame a b) (power stage next : ℕ) :
    HighFrame a (NLAPolynomialFullGcdOuterControl.callResult power stage next b) := by
  exact ⟨h.indices,h.registers⟩

end NLAPolynomialFullGcdOuterData
end
