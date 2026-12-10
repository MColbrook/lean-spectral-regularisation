module

/- Attributed higher-client port of ReferenceCauchyPencilInterpolationMetadataWork; original
guarded source SHA256 86bcb7f0e611b3fac5fa2a2ab92a209b7719886f7ed85e56e8cfe737fb542ae2.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilInterpolationDataWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilInterpolationMetadata
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAReferenceCauchyPencilLayout
open NLAFFTClientReferenceCauchyPencilInterpolationProgram NLAFFTClientReferenceCauchyPencilInterpolationCalls
open NLAFFTClientReferenceCauchyPencilInterpolationData

structure Ready (radix n k B : ℕ) (s : MachineState) extends Cached n k B s : Prop where
  values : s.indices 49106=valueBase radix n k B
  nodes : s.indices 49107=nodeBase radix n k B
  arena : s.indices 49108=interpolationBase radix n k B

theorem ready_high_transfer (radix n k B threshold : ℕ) (s t : MachineState)
    (h : Ready radix n k B s) (hThreshold : threshold≤49100)
    (hi : ∀i,threshold≤ i → t.indices i=s.indices i) : Ready radix n k B t := by
  refine ⟨cached_high_transfer n k B threshold s t h.toCached hThreshold hi,?_,?_,?_⟩
  · exact (hi 49106 (by omega)).trans h.values
  · exact (hi 49107 (by omega)).trans h.nodes
  · exact (hi 49108 (by omega)).trans h.arena

theorem node_arguments (radix n k B : ℕ) (s : MachineState)
    (h : Cached n k B s) (hV : s.indices 15=valueBase radix n k B)
    (hF : s.indices 17=nodeBase radix n k B) :
    let t:=prepared radix 2 3 nodeAssignments s
    Ready radix n k B t ∧ t.indices 0=samples n ∧ t.indices 16=nodeBase radix n k B := by
  constructor
  · refine ⟨cached_prepared radix 2 3 n k B s h _ (Or.inl rfl),?_,?_,?_⟩
    all_goals simp [prepared_index,nodeAssignments,run,applyAssignment,value,destination,
      hV,hF,h.zero,h.count,h.words,interpolationBase]
  · simp [prepared_index,nodeAssignments,run,applyAssignment,value,destination,
      hV,hF,h.zero,h.count,h.words]

theorem ready_prepared (radix b next n k B : ℕ) (s : MachineState)
    (h : Ready radix n k B s) (xs : List Assignment)
    (hx : xs=interpolationAssignments ∨ xs=copyAssignments ∨ xs=returnAssignments) :
    Ready radix n k B (prepared radix b next xs s) := by
  have hc:=cached_prepared radix b next n k B s h.toCached xs (Or.inr hx)
  refine ⟨hc,?_,?_,?_⟩
  · have hh : (prepared radix b next xs s).indices 49106=s.indices 49106 := by
      apply prepared_high
      rcases hx with rfl|rfl|rfl <;>
        simp [interpolationAssignments,copyAssignments,returnAssignments,destination]
    exact hh.trans h.values
  · have hh : (prepared radix b next xs s).indices 49107=s.indices 49107 := by
      apply prepared_high
      rcases hx with rfl|rfl|rfl <;>
        simp [interpolationAssignments,copyAssignments,returnAssignments,destination]
    exact hh.trans h.nodes
  · have hh : (prepared radix b next xs s).indices 49108=s.indices 49108 := by
      apply prepared_high
      rcases hx with rfl|rfl|rfl <;>
        simp [interpolationAssignments,copyAssignments,returnAssignments,destination]
    exact hh.trans h.arena

theorem interpolation_arguments (radix n k B : ℕ) (s : MachineState)
    (h : Ready radix n k B s) :
    let t:=prepared radix 4 5 interpolationAssignments s
    Ready radix n k B t ∧ t.indices 0=samples n ∧ t.indices 15=nodeBase radix n k B ∧
    t.indices 16=valueBase radix n k B ∧ t.indices 17=interpolationBase radix n k B := by
  refine ⟨ready_prepared radix 4 5 n k B s h _ (Or.inl rfl),?_⟩
  simp [prepared_index,interpolationAssignments,run,applyAssignment,value,destination,
    h.count,h.nodes,h.values,h.arena,h.zero]

theorem copy_arguments (radix n k B : ℕ) (s : MachineState)
    (h : Ready radix n k B s) :
    let t:=prepared radix 6 7 copyAssignments s
    Ready radix n k B t ∧ t.indices 0=samples n ∧ t.indices 1=samples n ∧
    t.indices 16=s.indices 3116 ∧ t.indices 17=B := by
  refine ⟨ready_prepared radix 6 7 n k B s h _ (Or.inr (Or.inl rfl)),?_⟩
  simp [prepared_index,copyAssignments,run,applyAssignment,value,destination,
    h.count,h.base,h.zero]

theorem return_values (radix n k B : ℕ) (s : MachineState) (h : Cached n k B s) :
    let t:=prepared radix 8 9 returnAssignments s
    t.indices 0=samples n ∧ t.indices 1=k ∧ t.indices 15=B ∧
    t.indices 16=liveEnd n B ∧ t.indices 17=liveEnd n B ∧ t.indices 18=liveEnd n B := by
  simp [prepared_index,returnAssignments,run,applyAssignment,value,destination,
    h.count,h.width,h.base,h.live,h.zero]

theorem callResult_memory (radix b next : ℕ) (s : MachineState) :
    (callResult radix b next s).memory=s.memory := rfl
theorem callResult_reals (radix b next : ℕ) (s : MachineState) :
    (callResult radix b next s).registers=s.registers := rfl
theorem callResult_indices (radix b next : ℕ) (s : MachineState) :
    (callResult radix b next s).indices=s.indices := rfl
theorem callResult_pc (radix b next : ℕ) (s : MachineState) :
    (callResult radix b next s).pc=address radix next := rfl

theorem cached_callResult (radix b next n k B : ℕ) (s : MachineState)
    (h : Cached n k B s) : Cached n k B (callResult radix b next s) :=
  cached_transfer n k B s _ h (fun _ _=>rfl)

theorem ready_callResult (radix b next n k B : ℕ) (s : MachineState)
    (h : Ready radix n k B s) : Ready radix n k B (callResult radix b next s) :=
  ready_high_transfer radix n k B 49100 s _ h (by decide) (fun _ _=>rfl)

theorem returned_halted (radix : ℕ) (s : MachineState) :
    Halted (interpolationProgram radix) (prepared radix 8 9 returnAssignments s) := by
  apply NLAFFTClientReferenceCauchyPencilInterpolationCalls.program_halted
  exact prepared_pc radix 8 9 returnAssignments s

end NLAFFTClientReferenceCauchyPencilInterpolationMetadata
