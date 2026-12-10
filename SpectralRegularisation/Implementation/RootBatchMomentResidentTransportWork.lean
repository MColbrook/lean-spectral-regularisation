module

public import SpectralRegularisation.Implementation.RootBatchInstallTriangularDescriptorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.Packed
def residentIndexPorts : List ℕ := [132701,132810,132702,132811,132812,132813,132814]
def residentRealPorts : List ℕ := [132730,132731,132732,132817]
theorem transport_resident_r {a f : MachineState} {N b rows w : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (r : ResidentR a N b rows w mat)
    (ip : ∀ k,k∈residentIndexPorts → f.indices k=a.indices k)
    (rp : ∀ k,k∈residentRealPorts → f.registers k=a.registers k)
    (front : a.indices 31≤f.indices 31) (mem : ∀ x,x<a.indices 31 → f.memory x=a.memory x) :
    ResidentR f N b rows w mat := by
  have cp (p : Bool) : f.indices (nextColumn p)=a.indices (nextColumn p) :=
    ip _ (by cases p <;> simp [nextColumn,residentIndexPorts])
  have bp (p : Bool) : f.indices (nextBias p)=a.indices (nextBias p) :=
    ip _ (by cases p <;> simp [nextBias,residentIndexPorts])
  refine ⟨(ip _ (by simp [residentIndexPorts])).trans r.count,
    (ip _ (by simp [residentIndexPorts])).trans r.height,(ip _ (by simp [residentIndexPorts])).trans r.bits,
    (rp _ (by simp [residentRealPorts])).trans r.mesh,(rp _ (by simp [residentRealPorts])).trans r.limit,
    (rp _ (by simp [residentRealPorts])).trans r.radix,(rp _ (by simp [residentRealPorts])).trans r.place,
    r.positive,r.small,r.budget,r.bounds,?_,?_,?_⟩
  · intro p;rw [cp];exact (r.cs p).trans front
  · intro p;rw [bp];exact (r.bs p).trans front
  · intro p;rw [cp,bp]
    constructor
    · intro j hj
      exact (mem _ (by have:=r.cs p;omega)).trans ((r.data p).1 j hj)
    · intro i hi
      exact (mem _ (by have:=r.bs p;omega)).trans ((r.data p).2 i hi)
#print axioms transport_resident_r
end NLARootBatch.MomentConstruction
end
