module

public import SpectralRegularisation.Implementation.RootBatchReferenceObservedLowSuffixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.ReferencePrecision
  NLARootBatch.ReferenceTransport NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector
  NLARootBatch.OccupiedGroups NLARootBatch.PrecisionGroups
open scoped Matrix.Norms.L2Operator
theorem observed_high_cutoff {p:Parameters} {A base:CMatrix p.n} {k:ℕ} {b ready selected:MachineState}
    (obs:RoundObservation p A base k b ready selected) (flag:selected.indices 114016=2)
    (τ:ℕ) (a:MachineState) (pc:a.pc=0) (cut:a.indices 185151=τ):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let level:=orderedLevel levels
    a.indices 180012=groupCount level → (∀ g,StoredRun level (a.indices 180013) g a.memory) →
    ∃ t f,execute highPrecisionScan t a=some f ∧ Halted highPrecisionScan f ∧
      t≤13*groupCount level+21+11*Nat.clog 2 (highCount level τ+1) ∧
      f.indices 185150=highCount level τ ∧ f.indices 185151=τ ∧ f.memory=a.memory ∧
      (∀ i:Fin p.n,i.val<f.indices 185150 ↔ τ<2^(level i)) ∧
      f.indices 185150*τ≤322*p.n*p.L ∧ f.indices 185150≤p.n ∧
      (∀ j,5≤j → j∉highIndexChanges → j≠181223 → j≠185150 → f.indices j=a.indices j) ∧
      ∀ j,4≤j → (j<185150 ∨ 185153<j) → f.registers j=a.registers j:=by
  intro levels level count rows
  obtain ⟨t,f,ex,halt,clock,cutoff,threshold,mem,prefixOK,mass,dim,indices,reals⟩:=
    scan_high_precision_directory level τ a pc (ordered_level_antitone levels) count cut rows
  have budget:(∑ i:Fin p.n,2^(level i))≤322*p.n*p.L:=by
    rw [show (∑ i:Fin p.n,2^(level i))=∑ i:Fin p.n,2^(levels i) from sorted_bit_mass levels]
    exact (observed_batch_precision obs flag).1
  exact ⟨_,_,ex,halt,clock,cutoff,threshold,mem,prefixOK,mass.trans budget,dim,indices,reals⟩
end NLARootBatch.MomentGeometry
end
