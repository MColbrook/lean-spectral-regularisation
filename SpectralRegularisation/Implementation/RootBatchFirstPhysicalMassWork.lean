module

public import SpectralRegularisation.Implementation.RootBatchFirstCountedSignsWork
public import SpectralRegularisation.Implementation.RootBatchGatherTrueMassWork

@[expose] public section

/-! The two real directions used in the true-overlap estimate are read
from the actual output memory at the base installed by the sign program.
The selected mass is measured on the matched true spectral nodes. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLAResolventTrueVectors
  NLAResolventVectorAccuracy
open scoped Matrix.Norms.L2Operator

theorem physical_direction {base : ℕ} {logic out : MachineState}
    (rel : NLAMemoryBaseCompiler.CoreRel 110900 110901 base logic out) (n b : ℕ) :
    storedOutputDirection n out.memory (base+b)=storedOutputDirection n logic.memory b := by
  ext i
  simp only [storedOutputDirection]
  rw [Nat.add_assoc,rel.memory]

def PhysicalMass {n : ℕ} (p : Parameters) (D : SourceData n 1 1) (z : Fin n→ℂ)
    (a f : MachineState) : Prop :=
  ∃ (dim : a.indices 0=n) (len : (selectedRows a).length=a.indices 107700) (k : ℕ),
    let m:=a.indices 107700
    let ids:=fun i=>Fin.cast dim (actualLabel a i len)
    let l:=fun i=>rowVec (sourceLeft D (D.μ (ids i)) 0)
    let r:=fun i=>colVec (sourceRight D (D.μ (ids i)) 0)
    let U:=storedOutputDirection n f.memory (a.indices 31+scaledOutputBase m n)
    let V:=storedOutputDirection n f.memory (a.indices 31+(scaledOutputBase m n+n))
    (∀ i,4*M p<candidateRatio D z (rankOnePick D z) (ids i)) ∧ scalingWitness true n k ∧ ‖U‖≤1/2 ∧ ‖V‖≤1/2 ∧
    (m:ℝ)/25 ≤ ∑ i : Fin m,if
      1/(16*(2^k:ℝ))≤‖inner ℂ (scaledFamily l l i) U‖ ∧
      1/(16*(2^k:ℝ))≤‖inner ℂ (scaledFamily r r i) V‖ then (1:ℝ) else 0

theorem signed_mass {n : ℕ} (p : Parameters) (D : SourceData n 1 1) (z : Fin n→ℂ) (a f : MachineState)
    (ticks : ℕ) (ready : GatherInput p D z a) (data : Signed p D z a f ticks) : PhysicalMass p D z a f := by
  obtain ⟨dim,len,k,logic,_,rel,_,marked,signs⟩:=data
  let ids:=fun i=>Fin.cast dim (actualLabel a i len)
  have hH : 0<D.H:=by linarith [D.H_large]
  have hi : D.H⁻¹≤1:=by apply (inv_le_one₀ hH).2;linarith [D.H_large]
  have near (i : Fin n) : ‖z i-D.μ i‖≤D.H⁻¹^(60*n):=by
    calc
      _ ≤ eta p*D.H⁻¹^(100*n) := ready.accuracy i
      _ ≤ D.H⁻¹^(100*n) := mul_le_of_le_one_left (by positivity) (NLARootAdoptionGeometryBridge.eta_le_one p)
      _ ≤ _ := pow_le_pow_of_le_one (inv_nonneg.mpr hH.le) hi (by omega)
  have hits:=mass_at_true_nodes D z ids near logic.memory signs
  refine ⟨dim,len,k,?_⟩
  dsimp only
  rw [physical_direction rel,physical_direction rel]
  exact ⟨marked,signs.witness,by simpa using signs.normLeft,by simpa using signs.normRight,hits⟩

end NLARootBatch.Gather
end
