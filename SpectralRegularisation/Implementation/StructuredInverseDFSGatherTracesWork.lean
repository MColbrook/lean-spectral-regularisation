module

public import SpectralRegularisation.Implementation.StructuredInverseDFSGatherProgramWork

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace NLAStructuredInverseDFSGatherTraces
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler NLARectangularCropRoot
  NLAStructuredInverseDFSLayout NLAStructuredInverseDFSLayoutProgram
  NLAStructuredInverseDFSGatherProgram NLAStructuredInverseDFSGatherCall

theorem square_source_before (N n w base : ℕ) (hN : N = n+n) (row column : Fin 2) :
    base+2*(row.val*n*N+column.val*n)+2*n*N ≤ blockDestination N n w base row column := by
  have hInput : base+2*(row.val*n*N+column.val*n)+2*n*N ≤ inputEnd N w base := by
    subst N
    fin_cases row <;> fin_cases column <;> dsimp [inputEnd,inputNodes,inputV,inputU] <;> nlinarith
  apply hInput.trans
  fin_cases row <;> fin_cases column <;>
    simp [blockDestination,lowerRight,lower,upper,principal] <;> omega

theorem vector_source_before (N n w base : ℕ) (hN : N = n+n) (column : Fin 2) :
    inputV N w base+2*column.val*n+2*w*N ≤
      (if column.val=0 then leftV N n w base else rightV N n w base) := by
  have hInput : inputV N w base+2*column.val*n+2*w*N ≤ inputEnd N w base := by
    subst N
    fin_cases column <;> dsimp [inputEnd,inputNodes] <;> nlinarith
  apply hInput.trans
  fin_cases column <;> simp [rightV,leftV,lowerRight,lower,upper,principal] <;> omega

theorem square_trace (N n w base : ℕ) (hSize : N = n+n) (row column : Fin 2) (s : MachineState)
    (hN : s.indices 6000 = N) (hn : s.indices 6002 = n) (hBase : s.indices 6003 = base)
    (hZero : s.indices 6010 = 0) (hTwo : s.indices 6012 = 2) (h : CacheValues N n w base s) :
    ∃ ticks final, ChainExecution (squareSources row column) s ticks final ∧
      ticks ≤ n*(12*n+13)+23 ∧
      readRect final.memory (blockDestination N n w base row column) n n =
        NLAMatrixMemoryRefinement.readBlock s.memory base N n row.val column.val ∧
      CacheValues N n w base final ∧
      (∀ x, x < blockDestination N n w base row column ∨
        blockDestination N n w base row column+2*n*n ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 6000 ≤ i → i ≤ 6052 → final.indices i = s.indices i) ∧
      (∀ i, 6100 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  have hArgs := square_arguments_values N n w base row column s hN hn hBase hZero hTwo h
  have hDest : ∀ a ∈ squareArguments row column, destination a < 6100 := by
    fin_cases row <;> fin_cases column <;> simp [squareArguments,destination]
  have hProtected : ∀ a ∈ squareArguments row column, destination a < 6000 ∨ 6053 ≤ destination a := by
    fin_cases row <;> fin_cases column <;> simp [squareArguments,destination]
  obtain ⟨ticks,final,he,ht,hValue,hm,hCore,hi,hr⟩ := gather_call (squareArguments row column) n N n
    (base+2*(row.val*n*N+column.val*n)) (blockDestination N n w base row column) s hArgs hDest hProtected
    (by omega) (Or.inl (square_source_before N n w base hSize row column))
  refine ⟨ticks,final,he,?_,?_,CacheValues.transfer N n w base h hCore,hm,hCore,hi,hr⟩
  · have hLength : (squareArguments row column).length = 12 := rfl
    rw [hLength] at ht
    omega
  · exact hValue.trans (stridedRect_square_block N n base row.val column.val s.memory)

theorem vector_trace (N n w base : ℕ) (hSize : N = n+n) (column : Fin 2) (s : MachineState)
    (hN : s.indices 6000 = N) (hn : s.indices 6002 = n) (hw : s.indices 6004 = w)
    (hZero : s.indices 6010 = 0) (h : CacheValues N n w base s) :
    ∃ ticks final, ChainExecution (vectorSources column) s ticks final ∧
      ticks ≤ w*(12*n+13)+18 ∧
      readRect final.memory (if column.val=0 then leftV N n w base else rightV N n w base) w n =
        stridedRect s.memory (inputV N w base+2*column.val*n) w N n ∧
      CacheValues N n w base final ∧
      (∀ x, x < (if column.val=0 then leftV N n w base else rightV N n w base) ∨
        (if column.val=0 then leftV N n w base else rightV N n w base)+2*w*n ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 6000 ≤ i → i ≤ 6052 → final.indices i = s.indices i) ∧
      (∀ i, 6100 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  have hArgs := vector_arguments_values N n w base column s hN hn hw hZero h
  have hDest : ∀ a ∈ vectorArguments column, destination a < 6100 := by
    fin_cases column <;> simp [vectorArguments,destination]
  have hProtected : ∀ a ∈ vectorArguments column, destination a < 6000 ∨ 6053 ≤ destination a := by
    fin_cases column <;> simp [vectorArguments,destination]
  obtain ⟨ticks,final,he,ht,hValue,hm,hCore,hi,hr⟩ := gather_call (vectorArguments column) w N n
    (inputV N w base+2*column.val*n) (if column.val=0 then leftV N n w base else rightV N n w base)
    s hArgs hDest hProtected (by omega) (Or.inl (vector_source_before N n w base hSize column))
  refine ⟨ticks,final,he,?_,hValue,CacheValues.transfer N n w base h hCore,hm,hCore,hi,hr⟩
  have hLength : (vectorArguments column).length = 7 := rfl
  rw [hLength] at ht
  omega

end NLAStructuredInverseDFSGatherTraces
