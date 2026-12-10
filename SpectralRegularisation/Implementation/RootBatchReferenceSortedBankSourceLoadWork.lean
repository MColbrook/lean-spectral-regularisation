module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedQRStoredTableWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedSourceViewWork
public import SpectralRegularisation.Implementation.RootBatchQRMatchedBankWork
public import SpectralRegularisation.Implementation.RootBatchQRPlaneSlotsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 9000000
namespace NLARootBatch.ReferenceTransport
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.PrecisionGroups NLARootBatch.Packed NLARootMixedQR NLARootBatch.ReferencePrecision

theorem column_source_ports {left : Bool} {s f : MachineState} {t : ℕ}
    (ex : execute (columnProgram left) t s=some f) :
    ∀ k, k ∈ [114003,114352,120002,120003,120004] → f.indices k=s.indices k := by
  intro k hk
  have safe : programKeepsIndex (columnProgram left) k := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> cases left <;> unfold programKeepsIndex <;> decide
  exact execute_keeps_index _ _ _ _ _ safe ex

/-- The fixed source gather preserves the dense factors and the same packed
matrix at every precision already present. Its dynamic output binds the
original sorted label, correctly oriented source, pole, actual bits and span. -/
theorem load_sorted_for_bank {n F packed : ℕ} {levels : Fin n → ℕ} {X W : CMatrix n}
    {poles : Fin n → ℂ} {s : MachineState} (left : Bool) (i : Fin n)
    {Q : Matrix (Fin n) (Fin i.val) ℂ} {R : Matrix (Fin i.val) (Fin i.val) ℂ}
    (view : SourceView n levels X W poles F s) (pc : s.pc=0)
    (dim : s.indices 178100=n) (rank : s.indices 178101=i.val)
    (dense : DenseFactors Q R s) (plane : QRPlanePlacement s n packed)
    (apart : packed+8*n≤s.indices 178110) :
    ∃ t f, execute (columnProgram left) t s=some f ∧ Halted (columnProgram left) f ∧
      Column left levels s i f ∧ SourceView n levels X W poles F f ∧
      DenseFactors Q R f ∧ QRPlanePlacement f n packed ∧ packed+8*n≤f.indices 178110 ∧
      (∀ b₀, MatchedQRBank s b₀ Q → MatchedQRBank f b₀ Q) ∧
      f.indices 178102=s.indices 178102 ∧
      t≤136+83*n+3*NLARootRealDyadicCount.ceiling (rowLength W (sortedPermutation levels i))+
          11*(Nat.clog 2 ((sortedPermutation levels i).val+1)+Nat.clog 2 (2^orderedLevel levels i+1)) := by
  have sq (j : Fin n) : s.memory (s.indices 114003+2*j.val)=(rowLength (physicalW n s) j)^2 := by
    rw [view.physical_left];exact view.squares j
  obtain ⟨t,f,ex,halt,clock,col⟩ := column_from_sorted left levels s pc view.rows i rank dim
    (view.right.trans view.live) (view.left.trans view.live) sq
  have grow := column_grows col
  have ptr := (column_table_ports ex).1
  have after := view.transport (view.live.trans grow)
    (fun a ha => col.prefix_memory a (ha.trans_le view.live)) (column_source_ports ex)
  refine ⟨t,f,ex,halt,col,after,column_dense_factors ex col dense,⟨?_,plane.room.trans grow⟩,
    ?_,?_,ptr 178102 (by decide) (by decide) (by decide),?_⟩
  · intro a b c
    have same : f.indices (qrSlicePort a b c)=s.indices (qrSlicePort a b c) := by
      apply ptr <;> cases a <;> cases b <;> cases c <;> decide
    exact same.trans (plane.pointers a b c)
  · rw [ptr 178110 (by decide) (by decide) (by decide)];exact apart
  · intro b₀ bank
    obtain ⟨mat,h,normal,adj⟩ := bank
    exact ⟨mat,fun a => column_packed_table ex col (h a),normal,adj⟩
  · simpa only [view.physical_left] using clock
end NLARootBatch.ReferenceTransport
end
