module

public import SpectralRegularisation.Implementation.RootAssemblyQRRecordedTraversalStartWork
public import SpectralRegularisation.Implementation.RootBatchReferenceQRAllocationArenaWork
public import SpectralRegularisation.Implementation.RootAssemblyQRTraversalAllocationWork
public import SpectralRegularisation.Implementation.RootAssemblyQRRecordedSourceLoaderWork
public import SpectralRegularisation.Implementation.RootAssemblyQRActualTraversalStartWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedFirstSourceWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedSourceViewWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootBatch.ReferenceTransport NLARootBatch.Packed NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator

theorem recorded_qr_start_with_arena {n frozen:ℕ} (levels:Fin n→ℕ) (X W:CMatrix n) (poles:Fin n→ℂ) (s:MachineState) (pc:s.pc=0)
    (view:SourceView n levels X W poles frozen s) (dim:s.indices 0=n):
    ∃ t f,execute initializePhysicalQR t s=some f ∧ Halted initializePhysicalQR f ∧ t≤8*n^2+32*n+37 ∧ f.indices 31=s.indices 31+8*n+denseSize n+denseSize n ∧
      QRHead (NLARootBatch.PrecisionGroups.orderedLevel levels) (RecordedSource levels X W poles frozen (s.indices 31) s.memory) (s.indices 31) f
        (0:Matrix (Fin n) (Fin 0) ℂ) (0:Matrix (Fin 0) (Fin 0) ℂ):=by
  let a:=firstState s
  let z:MachineState:={a with pc:=0}
  have start:=first_args s pc
  have nd:z.indices 178100=n:=by simp [z,a,firstState,dim]
  obtain ⟨t,f,run,halt,time,allocation,order,rank,storage,place,qp,room,mem,ports⟩:=allocate_traversal_with_arena z n rfl nd
  have cap:z.indices 31=s.indices 31:=by simp [z,a,firstState]
  let out:=relocateState firstColumnArgs.length f
  have ff:QRTableFrame f out:=⟨le_rfl,fun _ _=>rfl,fun _ _ _ _ _=>rfl,fun _ _=>rfl⟩
  have maintained:SourceView n levels X W poles frozen out:=by
    apply view.transport
    · change frozen≤f.indices 31
      exact view.live.trans (by rw [←cap];exact room)
    · intro x hx
      exact mem x (by rw [cap];exact hx.trans_le view.live)
    · intro port hp
      apply (ports port hp).trans
      have ne₁:port≠178100:=by simp only [List.mem_cons,List.not_mem_nil,or_false] at hp;omega
      have ne₂:port≠178101:=by simp only [List.mem_cons,List.not_mem_nil,or_false] at hp;omega
      simp [z,a,firstState,Function.update_of_ne ne₁,Function.update_of_ne ne₂]
  refine ⟨_,out,execute_sequence _ _ s a f 2 t start.1 start.2 run,halted_sequence _ _ _ halt,by omega,show f.indices 31=_ by rw [allocation,cap],
    ⟨⟨maintained,fun x lo=>mem x (by rw [cap];exact lo)⟩,order,rank,?_,?_,?_,dense_factors_transport storage ff⟩⟩
  · intro i no
    omega
  · rw [←cap]
    exact place.transport ff
  · change s.indices 31+8*n ≤ f.indices 178110
    rw [qp,cap]
end NLARootMixedQR
end
