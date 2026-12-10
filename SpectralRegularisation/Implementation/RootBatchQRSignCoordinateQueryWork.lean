module

public import SpectralRegularisation.Implementation.RootBatchQRSignMatrixEntriesWork
public import SpectralRegularisation.Implementation.RootBatchGeneralCachedProxyWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLARootBatch.Proxy
open scoped BigOperators

theorem sign_integer_bounds {n b : ℕ} (positive : 1≤n) (budget : (2*n)^4≤2^b) (side : Bool) (x : ℝ)
    (amp : |x|≤signMatrixScale b side) :
    -(groupMantissa b:ℤ)≤signMatrixDigit b side x ∧ signMatrixDigit b side x≤(groupMantissa b:ℤ):=by
  have sp:=sign_matrix_scale_pos b side
  have epos : 0<groupMesh b:=by unfold groupMesh groupScale;positivity
  have unit : |x/signMatrixScale b side|≤1:=by rw [abs_div,abs_of_pos sp];exact (div_le_one₀ sp).mpr amp
  have cap:=(dyadic_target_choices n b positive budget).2.2.2.2
  change 1≤(groupMantissa b:ℝ)*groupMesh b at cap
  have inside:=abs_le.mp (unit.trans cap)
  have r:=component_mesh_bounds (x/signMatrixScale b side) (groupMesh b) (groupMantissa b) epos (by simpa only [neg_mul] using inside)
  exact ⟨r.1,r.2.1⟩

theorem sign_real_component_query {n b m : ℕ} (s : MachineState) (pc : s.pc=0) (side : Bool)
    (sig : MachineState) (raw nom : Bool→ℕ) (sg : SignBank n sig raw nom)
    (field : ℕ→ℕ→ℝ) (budget : (2*n)^4≤2^b) (amp : ∀ i<m,∀ j<n,|field i j|≤signMatrixScale b side)
    (dim : s.indices 131000=n) (height : s.indices 131011=m) (kb : s.indices 131012=26*b) (zero : s.indices 131022=0)
    (H : s.registers 131010=(groupMantissa b:ℝ)) (rd : s.registers 131015=((2^(26*b):ℕ):ℝ))
    (place : s.registers 131016=((2^(26*b):ℕ):ℝ)^m) (mesh : s.registers 131024=signMatrixScale b side*groupMesh b)
    (table : Resident (26*b) m n (groupMantissa b:ℤ) (fun i j=>signMatrixDigit b side (field i j))
      (s.indices 131001) (s.indices 131013) s.memory)
    (cols : s.indices 131001+n≤s.indices 131014) (bias : s.indices 131013+m≤s.indices 131014)
    (signs : ∀ j<n,s.memory (s.indices 131002+j)=sig.memory (raw side+j)) (scaled : s.memory (s.indices 131023)=sig.memory (nom side)) :
    ∃ t f,execute signedQuery t s=some f ∧ Halted signedQuery f ∧ t≤11*n+m*(7*(26*b)+27)+13 ∧
      (∀ i<m,f.memory (s.indices 131014+i)=∑ j∈Finset.range n,signMatrixWord b side (field i j)*sig.memory (nom side+j)) ∧
      ∀ x,(x<s.indices 131014 ∨ s.indices 131014+m≤x) → f.memory x=s.memory x:=by
  have pos:=sg.dim
  have constants:=dyadic_target_choices n b pos budget
  obtain ⟨t,f,go,hh,time,val,_,frame⟩:=bank_query_resident sig raw nom sg s pc side (26*b) m (groupMantissa b:ℤ)
    (fun i j=>signMatrixDigit b side (field i j)) (by exact_mod_cast constants.1) constants.2.2.1
    (fun i hi j hj=>sign_integer_bounds pos budget side _ (amp i hi j hj)) dim height kb zero H rd place table cols bias signs scaled
  refine ⟨t,f,go,hh,time,?_,frame⟩
  intro i hi;rw [val i hi,mesh];rfl
end NLARootBatch.Packed
end
