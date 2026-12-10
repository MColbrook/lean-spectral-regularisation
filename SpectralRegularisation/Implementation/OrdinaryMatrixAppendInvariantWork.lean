module

public import SpectralRegularisation.Implementation.OrdinaryMatrixAppendProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAOrdinaryMatrixAppendInvariant
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAOrdinaryMatrixAppendProgram

structure Cached (rows count source tail output row : ℕ) (s : MachineState) : Prop where
 rows_eq : s.indices 49700=rows
 count_eq : s.indices 49701=count
 source_eq : s.indices 49702=source
 tail_eq : s.indices 49703=tail
 output_eq : s.indices 49704=output
 counter_eq : s.indices 49705=row
 source_cursor : s.indices 49706=source+row*(2*count)
 tail_cursor : s.indices 49707=tail+2*row
 output_cursor : s.indices 49708=output+row*(2*(count+1))
 source_stride : s.indices 49709=2*count
 output_stride : s.indices 49710=2*(count+1)
 capacity : s.indices 49711=count+1
 zero_eq : s.indices 49790=0
 one_eq : s.indices 49791=1
 two_eq : s.indices 49792=2

structure Invariant (rows count source tail output : ℕ)
    (initial : MachineState) (row : ℕ) (s : MachineState) : Prop where
 cached : Cached rows count source tail output row s
 entries : ∀j,j< row → ∀i,i< count →
   readComplex s.memory output (j*(count+1)+i)=readComplex initial.memory source (j*count+i)
 tails : ∀j,j< row → readComplex s.memory output (j*(count+1)+count)=
   readComplex initial.memory tail j
 memoryFrame : ∀x,x< output ∨ output+row*(2*(count+1))≤ x → s.memory x=initial.memory x
 indexFrame : ∀i,49800≤ i → s.indices i=initial.indices i
 realFrame : ∀i,32≤ i → s.registers i=initial.registers i

theorem cached_transfer (rows count source tail output row : ℕ) (s t : MachineState)
    (h : Cached rows count source tail output row s)
    (hi : ∀i,49700≤ i → t.indices i=s.indices i) :
    Cached rows count source tail output row t := by
  exact ⟨(hi 49700 (by decide)).trans h.rows_eq,
    (hi 49701 (by decide)).trans h.count_eq,
    (hi 49702 (by decide)).trans h.source_eq,
    (hi 49703 (by decide)).trans h.tail_eq,
    (hi 49704 (by decide)).trans h.output_eq,
    (hi 49705 (by decide)).trans h.counter_eq,
    (hi 49706 (by decide)).trans h.source_cursor,
    (hi 49707 (by decide)).trans h.tail_cursor,
    (hi 49708 (by decide)).trans h.output_cursor,
    (hi 49709 (by decide)).trans h.source_stride,
    (hi 49710 (by decide)).trans h.output_stride,
    (hi 49711 (by decide)).trans h.capacity,
    (hi 49790 (by decide)).trans h.zero_eq,
    (hi 49791 (by decide)).trans h.one_eq,
    (hi 49792 (by decide)).trans h.two_eq⟩

theorem invariant_pc (rows count source tail output row pc : ℕ) (initial s : MachineState)
    (h : Invariant rows count source tail output initial row s) :
    Invariant rows count source tail output initial row {s with pc:=pc} :=
  ⟨cached_transfer rows count source tail output row s _ h.cached (fun _ _=>rfl),
    h.entries,h.tails,h.memoryFrame,h.indexFrame,h.realFrame⟩

theorem source_row_before_output (rows count source output row : ℕ) (hr : row< rows)
    (h : source+rows*(2*count)≤ output) :
    source+row*(2*count)+2*count≤ output := by
  have hm:=Nat.mul_le_mul_right (2*count) (Nat.succ_le_of_lt hr)
  nlinarith only [hm,h]

theorem tail_row_before_output (rows tail output row : ℕ) (hr : row< rows)
    (h : tail+2*rows≤ output) : tail+2*row+2≤ output := by omega

theorem read_row_address (memory : ℕ→ℝ) (source count row i : ℕ) :
    readComplex memory (source+row*(2*count)) i=
      readComplex memory source (row*count+i) := by
  apply Complex.ext
  · change memory ((source+row*(2*count))+2*i)=memory (source+2*(row*count+i))
    congr 1
    ring
  · change memory ((source+row*(2*count))+2*i+1)=memory (source+2*(row*count+i)+1)
    congr 1
    ring

theorem read_prefix (before after : ℕ→ℝ) (base i limit : ℕ)
    (hm : ∀x,x< limit → after x=before x) (he : base+2*(i+1)≤ limit) :
    readComplex after base i=readComplex before base i := by
  apply Complex.ext
  · exact hm (base+2*i) (by omega)
  · exact hm (base+2*i+1) (by omega)

theorem input_prefix (rows count source tail output row : ℕ) (initial s : MachineState)
    (h : Invariant rows count source tail output initial row s) :
    ∀x,x< output → s.memory x=initial.memory x := by
  intro x hx
  exact h.memoryFrame x (Or.inl hx)

end NLAOrdinaryMatrixAppendInvariant
