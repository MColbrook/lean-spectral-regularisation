module

public import SpectralRegularisation.Implementation.PolynomialHalfGcdRunSpecWork

@[expose] public section

/-! Consequences of the derived child-run memory frame. Ancestor stack cells
lie below the child's cursor and above the whole arena. Old coefficient words
lie below its allocation frontier. Neither region is a saved-frame oracle. -/

noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
namespace NLAPolynomialHalfGcdRunFrame
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAPolynomialHalfGcdRunSpec
open NLAPolynomialFirstChildEntry (parentMetadata)

theorem before_frontier (radix B : ℕ) (f g : Polynomial ℂ) (initial final : MachineState) (ticks : ℕ)
    (run : NodeRun radix B f g initial ticks final) (x : ℕ)
    (hx : x < initial.indices 1600+initial.indices 1601) : final.memory x = initial.memory x := by
  have mono := run.completed.frontier_mono
  have bound := run.arena_bound
  exact run.memory_frame x (Or.inl hx) (Or.inl (by omega))

theorem ancestor_stack (radix B : ℕ) (f g : Polynomial ℂ) (initial final : MachineState) (ticks : ℕ)
    (run : NodeRun radix B f g initial ticks final) (x : ℕ)
    (hLower : initial.indices 1605 ≤ x)
    (hUpper : x < initial.indices 1605+initial.indices 1590) : final.memory x = initial.memory x := by
  exact run.memory_frame x (Or.inr (run.arena_bound.trans hLower)) (Or.inl hUpper)

theorem coefficient_prefix (radix B : ℕ) (f g : Polynomial ℂ) (initial final : MachineState) (ticks : ℕ)
    (run : NodeRun radix B f g initial ticks final) (base count : ℕ)
    (hEnd : base+2*count ≤ initial.indices 1600+initial.indices 1601) (i : ℕ) (hi : i < count) :
    readComplex final.memory base i = readComplex initial.memory base i := by
  exact NLAPolynomialEuclideanMatrix.readComplex_before initial.memory final.memory base count _ i hi hEnd
    (fun x hx => before_frontier radix B f g initial final ticks run x hx)

theorem saved_values_getD (parent : MachineState) (m i : ℕ) (hi : i < 31) :
    (List.ofFn (fun j : Fin 31 => parentMetadata parent m j.val)).getD i 0 = parentMetadata parent m i := by
  have h : i < (List.ofFn (fun j : Fin 31 => parentMetadata parent m j.val)).length := by simpa using hi
  rw [List.getD_eq_getElem _ 0 h,List.getElem_ofFn]

theorem saved_values_bound (parent : MachineState) (m B : ℕ)
    (hBound : ∀ i < 31, parentMetadata parent m i ≤ B) :
    ∀ q ∈ List.ofFn (fun j : Fin 31 => parentMetadata parent m j.val), q ≤ B := by
  intro q hq
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
  exact hBound j.val j.isLt

end NLAPolynomialHalfGcdRunFrame
end
