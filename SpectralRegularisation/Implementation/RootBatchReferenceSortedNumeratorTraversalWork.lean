module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorCursorStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.PrecisionGroups
  NLARootIndividualReference NLARootBatch.ReferencePrecision

def rowPriceAt {n r l : ℕ} (D : SourceData n r l) (left : Bool) (levels : Fin n→ℕ) (k : ℕ) : ℕ :=
  if h : k<n then rowPrice D left levels ⟨k,h⟩ else 0

theorem numerator_prefix_execution {n r l F G start count matrix poles : ℕ} {left : Bool}
    {D : SourceData n r l} {levels : Fin n→ℕ} {origin : ℕ→ℝ} {s : MachineState}
    (inv : NumeratorCursor left D levels F G start count matrix poles 0 origin s)
    (fv : F≤matrix) (raw : G≤matrix) (sep : matrix+2*(count*numeratorWidth left r l)≤poles)
    (limit : start+count≤n) (k : ℕ) (bound : k≤count) :
    ∃ t f, execute (collectNumeratorRows left) t s=some f ∧
      NumeratorCursor left D levels F G start count matrix poles k origin f ∧
      t≤∑ j∈Finset.range k,rowPriceAt D left levels (start+j) := by
  induction k with
  | zero => exact ⟨0,s,rfl,inv,by simp⟩
  | succ k ih =>
    obtain ⟨t,f,ex,ready,cost⟩:=ih (by omega)
    obtain ⟨u,g,next,done,price⟩:=numerator_cursor_step ready fv raw sep limit (by omega)
    refine ⟨t+u,g,NLAScalarTrialSelector.execute_trans _ _ _ _ _ _ ex next,done,?_⟩
    rw [Finset.sum_range_succ]
    have valid : start+k<n:=by omega
    exact Nat.add_le_add cost (by simpa only [rowPriceAt,dif_pos valid] using price)

/-- The guard actually halts on the first rank beyond the run. Both
coefficient and pole arrays for the entire group are in that final store. -/
theorem collect_numerator_rows {n r l F G start count matrix poles : ℕ} {left : Bool}
    {D : SourceData n r l} {levels : Fin n→ℕ} {origin : ℕ→ℝ} {s : MachineState}
    (inv : NumeratorCursor left D levels F G start count matrix poles 0 origin s)
    (fv : F≤matrix) (raw : G≤matrix) (sep : matrix+2*(count*numeratorWidth left r l)≤poles)
    (limit : start+count≤n) :
    ∃ t f, execute (collectNumeratorRows left) t s=some f ∧ Halted (collectNumeratorRows left) f ∧
      NumeratorRows left D levels start count matrix poles f.memory ∧
      (∀ x, x<matrix → f.memory x=origin x) ∧
      f.indices 181230=matrix ∧ f.indices 181231=poles ∧ f.indices 31=poles+2*count ∧
      SourceView n levels D.X₀ D.W₀ D.eigenvals F f ∧ NumeratorInputs D G f ∧
      t≤1+∑ j∈Finset.range count,rowPriceAt D left levels (start+j) := by
  obtain ⟨t,s',ex,cur,price⟩:=numerator_prefix_execution inv fv raw sep limit count le_rfl
  obtain ⟨stop,hf⟩:=numerator_loop_exit (numeratorCycleBody left) s' cur.pc (by rw [cur.stop,cur.rank])
  refine ⟨t+1,_,NLAScalarTrialSelector.execute_trans _ _ _ _ _ _ ex stop,hf,cur.rows,cur.prefix_memory,
    cur.first,cur.pole_base,cur.top,?_,?_,by omega⟩
  · exact cur.view.transport cur.view.live (fun _ _=>rfl) (fun _ _=>rfl)
  · exact cur.operands.transport (fun _ _=>rfl) (fun _ _=>rfl)
end NLARootBatch.ReferenceTransport
end
