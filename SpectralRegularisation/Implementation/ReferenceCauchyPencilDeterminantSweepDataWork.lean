module

public import SpectralRegularisation.Implementation.ReferenceCauchyPencilDeterminantSweepProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAReferenceCauchyPencilDeterminantSweep
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree

def nodeSource (k table node : ℕ) : ℕ := table+2*(node*k*k)
def nodeValue (k table p0 node : ℕ) (memory : ℕ→ℝ) : ℂ :=
  (NLAExactPivotDeterminantDraft.sourceMatrix k (nodeSource k table node) memory).det*
    readComplex memory p0 node

structure SweepData (N k table p0 output arena done : ℕ) (original : MachineState)
    (s : MachineState) : Prop where
  count : s.indices 43400=N
  order : s.indices 43401=k
  tableArg : s.indices 43402=table
  valuesArg : s.indices 43403=p0
  outputArg : s.indices 43404=output
  arenaArg : s.indices 43405=arena
  counter : s.indices 43406=done
  zero : s.indices 43407=0
  one : s.indices 43408=1
  two : s.indices 43409=2
  stride : s.indices 43410=2*k*k
  completed : ∀ j,j<done → readComplex s.memory output j=nodeValue k table p0 j original.memory
  memory : ∀ x,(x<output ∨ output+2*N≤x) → (x<arena ∨ arena+2*k*k≤x) → s.memory x=original.memory x
  indices : ∀ i,43500 ≤ i → s.indices i=original.indices i
  reals : ∀ i,32 ≤ i → s.registers i=original.registers i

theorem SweepData.pc_transfer {N k table p0 output arena done : ℕ} {original s : MachineState}
    (h : SweepData N k table p0 output arena done original s) (pc : ℕ) :
    SweepData N k table p0 output arena done original {s with pc:=pc} := by
  exact ⟨h.count,h.order,h.tableArg,h.valuesArg,h.outputArg,h.arenaArg,h.counter,h.zero,h.one,h.two,h.stride,
    h.completed,h.memory,h.indices,h.reals⟩

theorem node_source_end (N k table output done : ℕ) (hDone : done<N)
    (hTable : table+2*(N*k*k)≤output) : nodeSource k table done+2*k*k≤output := by
  have h:=Nat.mul_le_mul_right (2*k*k) (show done+1≤N by omega)
  dsimp only [nodeSource]
  nlinarith only [h,hTable]

theorem readComplex_shift (memory : ℕ→ℝ) (base j : ℕ) :
    readComplex memory (base+2*j) 0=readComplex memory base j := by
  simp [readComplex,Nat.add_assoc]

theorem sourceMatrix_prefix (k source stop : ℕ) (before after : ℕ→ℝ)
    (hEnd : source+2*k*k≤stop) (hMemory : ∀ x,x<stop → after x=before x) :
    NLAExactPivotDeterminantDraft.sourceMatrix k source after=
      NLAExactPivotDeterminantDraft.sourceMatrix k source before := by
  ext row column
  have hr : row.val+1≤k:=row.isLt
  have hc : column.val<k:=column.isLt
  have hm:=Nat.mul_le_mul_right k hr
  have hIndex : row.val*k+column.val<k*k:=by nlinarith only [hm,hc]
  have hRe : source+2*(row.val*k+column.val)<stop := by nlinarith only [hIndex,hEnd]
  have hIm : source+2*(row.val*k+column.val)+1<stop := by nlinarith only [hIndex,hEnd]
  simp only [NLAExactPivotDeterminantDraft.sourceMatrix,readComplex]
  rw [hMemory _ hRe,hMemory _ hIm]

end NLAReferenceCauchyPencilDeterminantSweep
