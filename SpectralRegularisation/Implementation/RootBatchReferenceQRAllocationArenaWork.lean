module

public import SpectralRegularisation.Implementation.RootAssemblyQRTraversalAllocationWork
public import SpectralRegularisation.Implementation.RootAssemblyQRDenseInitialStateWork
public import SpectralRegularisation.Implementation.RootBatchQRPlaneSlotsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Packed

theorem allocate_traversal_with_arena (s:MachineState) (n:ℕ) (pc:s.pc=0) (dim:s.indices 178100=n):
    ∃ t f,execute allocateTraversal t s=some f ∧ Halted allocateTraversal f ∧ t≤8*n^2+32*n+34 ∧ f.indices 31=s.indices 31+8*n+denseSize n+denseSize n ∧
      f.indices 178100=n ∧ f.indices 178101=0 ∧ DenseFactors (0:Matrix (Fin n) (Fin 0) ℂ) (0:Matrix (Fin 0) (Fin 0) ℂ) f ∧
      QRPlanePlacement f n (s.indices 31) ∧ f.indices 178110=s.indices 31+8*n ∧ s.indices 31≤f.indices 31 ∧
      (∀ z:ℕ,z<s.indices 31 → f.memory z=s.memory z) ∧
      (∀ port:ℕ,port∈[114003,114352,120002,120003,120004] → f.indices port=s.indices port):=by
  obtain ⟨t,a,run,halt,price,first,places,_,mem,_,_⟩:=qr_allocate_planes s pc n dim
  have d:a.indices 178100=n:=(execute_keeps_index qrAllocatePlanes 178100 t s a (by unfold programKeepsIndex;decide +kernel) run).trans dim
  let z:MachineState:={a with pc:=0}
  obtain ⟨u,f,run',halt',price',rank,dim',dense,qp,_,top,mem',hi⟩:=reserve_empty_factors z n rfl d
  have room:s.indices 31+8*n≤f.indices 31:=by change f.indices 31=a.indices 31+denseSize n+denseSize n at top;omega
  have place:QRPlanePlacement f n (s.indices 31):=by
    refine ⟨?_,room⟩
    intro side im ex
    have same:f.indices (qrSlicePort side im ex)=z.indices (qrSlicePort side im ex):=by
      apply hi <;> cases side <;> cases im <;> cases ex <;> decide
    rw [same,qr_slice_port]
    exact places side im (if ex then side else !side)
  let out:=relocateState qrAllocatePlanes.length f
  have ff:QRTableFrame f out:=⟨le_rfl,fun _ _=>rfl,fun _ _ _ _ _=>rfl,fun _ _=>rfl⟩
  have whole:=execute_sequence _ _ s a f t u run halt run'
  refine ⟨_,out,whole,halted_sequence _ _ _ halt',?_,show f.indices 31=_ by change f.indices 31=a.indices 31+denseSize n+denseSize n at top;rw [top,first],dim',rank,dense_factors_transport dense ff,
    ⟨place.pointers,place.room⟩,qp.trans first,by change s.indices 31≤f.indices 31;omega,?_,?_⟩
  · rw [pow_two];omega
  · intro i lo
    exact (mem' i (by change i<a.indices 31;omega)).trans (mem i lo)
  · intro i low
    apply execute_keeps_index _ _ _ _ _ _ whole
    simp only [List.mem_cons,List.not_mem_nil,or_false] at low
    rcases low with rfl|rfl|rfl|rfl|rfl <;> unfold programKeepsIndex <;> decide +kernel
end NLARootMixedQR
end
