module

public import SpectralRegularisation.Implementation.RootBatchMomentSingletonDiagonalCodeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation
def singletonDiagonalAddressFor (a : MachineState) (i : ℕ) :=
  a.indices 192100+2*((a.indices 192104+i)*a.indices 192101+(a.indices 192104+i))
structure SingletonDiagonalPrefix (a : MachineState) (k j : ℕ) (s : MachineState) : Prop where
  count : s.indices 192501=j
  indices : ∀ z,singletonDiagonalIndexPrivate (some z)=false → s.indices z=a.indices z
  registers : ∀ z,singletonDiagonalRealPrivate (some z)=false → s.registers z=a.registers z
  done : ∀ i,i<j → NLAPolynomialDegree.readComplex s.memory (singletonDiagonalAddressFor a i) 0=
    (a.registers 192520:ℂ)*NLAPolynomialDegree.readComplex a.memory (a.indices 192530) (i*k+i)
  unchanged : ∀ x,(∀ i,i<j → x≠singletonDiagonalAddressFor a i ∧ x≠singletonDiagonalAddressFor a i+1) →
    s.memory x=a.memory x
theorem singleton_diagonal_addresses_separated (a : MachineState) (i j : ℕ) (less : i<j) :
    singletonDiagonalAddressFor a i+2≤singletonDiagonalAddressFor a j := by
  have form (t : ℕ) : singletonDiagonalAddressFor a t=
      a.indices 192100+2*((a.indices 192104+t)*(a.indices 192101+1)) := by
    unfold singletonDiagonalAddressFor
    ring
  rw [form,form]
  have strict:=Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left less (a.indices 192104))
    (show 0<a.indices 192101+1 by omega)
  omega
theorem SingletonDiagonalPrefix.frozen {a s : MachineState} {k j : ℕ}
    (inv : SingletonDiagonalPrefix a k j s) : ∀ x,x<a.indices 192100 → s.memory x=a.memory x := by
  intro x low
  apply inv.unchanged x
  intro i _
  have lower : a.indices 192100≤singletonDiagonalAddressFor a i:=Nat.le_add_right _ _
  constructor <;>omega
theorem SingletonDiagonalPrefix.address {a s : MachineState} {k j : ℕ}
    (inv : SingletonDiagonalPrefix a k j s) : singletonDiagonalAddress s=singletonDiagonalAddressFor a j := by
  simp only [singletonDiagonalAddress,singletonDiagonalAddressFor,inv.count,
    inv.indices 192100 (by decide +kernel),inv.indices 192104 (by decide +kernel),inv.indices 192101 (by decide +kernel)]
theorem SingletonDiagonalPrefix.source {a s : MachineState} {k j : ℕ}
    (inv : SingletonDiagonalPrefix a k j s) (dimension : a.indices 192407=k) :
    singletonDiagonalSource s=a.indices 192530+2*(j*k+j) := by
  simp only [singletonDiagonalSource,inv.count,dimension,
    inv.indices 192530 (by decide +kernel),inv.indices 192407 (by decide +kernel)]
#print axioms singleton_diagonal_addresses_separated
#print axioms SingletonDiagonalPrefix.frozen
#print axioms SingletonDiagonalPrefix.address
#print axioms SingletonDiagonalPrefix.source
end NLARootBatch.MomentConstruction
end
