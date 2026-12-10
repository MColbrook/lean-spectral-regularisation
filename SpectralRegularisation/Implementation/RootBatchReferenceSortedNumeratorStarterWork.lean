module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorInputsWork
public import SpectralRegularisation.Implementation.RootBatchLiteralEntryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLANaturalIndexCode NLARootInitialReferenceController

def saveStarterNumerators : List Assignment := [.literal 181215 0,.literal 181210 1,.literal 181211 1,
  .add 181212 17 181215,.add 181213 17 181215]

/-- The actual rank-one batch starter publishes one common raw column at
index 17 for Q and S. Preserve both rank-one views under the general
group-cofactor ABI for subsequent source preprocessing. -/
theorem save_starter_numerators {n : ℕ} (D : SourceData n 1 1) (s : MachineState) (pc : s.pc=0)
    (data : SourceWords n s D) (bounds : NLARootLiteralInitialRoots.Spans n s) :
    ∃ f, execute (program saveStarterNumerators) 5 s=some f ∧ Halted (program saveStarterNumerators) f ∧
      NumeratorInputs D (s.indices 31) f ∧ f.memory=s.memory ∧ f.registers=s.registers ∧
      ∀ k, k∉[181215,181210,181211,181212,181213] → f.indices k=s.indices k := by
  let f:=run saveStarterNumerators s
  have h:=program_correct saveStarterNumerators s pc
  have p : f.indices 181212=s.indices 17 ∧ f.indices 181213=s.indices 17 := by
    simp [f,saveStarterNumerators,run,applyAssignment,destination,value]
  have m:f.memory=s.memory:=run_memory _ _
  have v : NLAFFTClientCauchyDenseCanonicalData.rawMatrix s.memory (s.indices 17) n 1=
      NLARootOldPoleOneColumn.column (NLAIndividualMatrixVector.readVector n s.memory (s.indices 17)) := by
    ext i j
    have h0 : j.val=0:=by omega
    change NLAPolynomialDegree.readComplex s.memory (s.indices 17) (i.val*1+j.val)=
      NLAPolynomialDegree.readComplex s.memory (s.indices 17) i.val
    rw [h0,Nat.mul_one,Nat.add_zero]
  obtain ⟨_,_,_,_,q,side,_⟩:=data
  have span:=bounds.2.2.1
  refine ⟨f,h.1,h.2.1,⟨?_,?_,?_,?_,?_,?_⟩,m,run_reals _ _,?_⟩
  · simp [f,saveStarterNumerators,run,applyAssignment,destination,value]
  · simp [f,saveStarterNumerators,run,applyAssignment,destination,value]
  · simpa only [p.1,Nat.mul_one] using span
  · simpa only [p.2,Nat.mul_one] using span
  · rw [p.1,m];exact v.trans q.symm
  · rw [p.2,m];exact v.trans side.symm
  · intro k hk;apply run_index_outside;intro a ha eq
    exact hk (by simpa [saveStarterNumerators,destination] using List.mem_map.mpr ⟨a,ha,eq.symm⟩)
end NLARootBatch.ReferenceTransport
end
