module

public import SpectralRegularisation.Implementation.RootAssemblyGrowingStoredCoreWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorInputsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.FactoredPerturbation
open Matrix DeterministicSpectralRegularisation NLAFFTClientCauchyDenseCanonicalData NLAResolventTrueVectors
  NLARootBatch.ReferenceTransport NLANaturalIndexCode

def publishGrowingSource:List Assignment:=[.literal 184299 0,.add 0 184000 184299,.add 1 184020 184299,.add 2 132853 184299,
  .add 16 184021 184299,.add 17 184205 184299,.add 18 132854 184299,
  .add 181210 184020 184299,.add 181211 132853 184299,.add 181212 184021 184299,.add 181213 132854 184299]

theorem publish_actual_source {n r l:ℕ} {M:CMatrix n} (D:SourceData n r l) (s:MachineState) (pc:s.pc=0) (dim:s.indices 184000=n)
    (data:StoredFactorization M r l D.Q D.F D.S s):
    ∃ f,execute (program publishGrowingSource) 11 s=some f ∧ Halted (program publishGrowingSource) f ∧
      NumeratorInputs D (s.indices 31) f ∧ f.indices 0=n ∧ f.indices 1=r ∧ f.indices 2=l ∧
      rawMatrix f.memory (f.indices 16) n r=D.Q ∧ rawMatrix f.memory (f.indices 17) r l=D.F ∧
      rawMatrix f.memory (f.indices 18) n l=D.S ∧ f.indices 17+2*r*l≤s.indices 31 ∧
      f.indices 31=s.indices 31 ∧ f.memory=s.memory ∧ f.registers=s.registers ∧
      (∀ i,i∉publishGrowingSource.map destination → f.indices i=s.indices i):=by
  let f:=run publishGrowingSource s
  have e:=program_correct publishGrowingSource s pc
  have pts:f.indices 0=n ∧ f.indices 1=r ∧ f.indices 2=l ∧ f.indices 16=s.indices 184021 ∧
      f.indices 17=s.indices 184205 ∧ f.indices 18=s.indices 132854 ∧ f.indices 181210=r ∧ f.indices 181211=l ∧
      f.indices 181212=s.indices 184021 ∧ f.indices 181213=s.indices 132854:=by
    simp [f,publishGrowingSource,run,applyAssignment,destination,value,Function.update,dim,data.rword,data.lword]
  obtain ⟨nn,rr,ll,qp,fp,sp,ra,la,qw,sw⟩:=pts
  have old:f.memory=s.memory:=run_memory _ _
  have keep(i:ℕ)(outside:i∉publishGrowingSource.map destination):f.indices i=s.indices i:=by
    apply run_index_outside;intro x hx eq;exact outside (List.mem_map.mpr ⟨x,hx,eq.symm⟩)
  refine ⟨f,e.1,e.2.1,⟨ra,la,?_,?_,?_,?_⟩,nn,rr,ll,?_,?_,?_,?_,keep _ (by decide),old,run_reals _ _,keep⟩
  · rw [qw];exact data.qspan
  · rw [sw];exact data.sspan
  · rw [qw,old];exact data.qwords
  · rw [sw,old];exact data.swords
  · rw [qp,old];exact data.qwords
  · rw [fp,old];exact data.fwords
  · rw [sp,old];exact data.swords
  · rw [fp];exact data.fspan
end NLARootBatch.FactoredPerturbation
end
