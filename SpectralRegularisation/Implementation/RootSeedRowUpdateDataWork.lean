module

public import SpectralRegularisation.Implementation.RootSeedRowUpdateSetupWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedRowUpdateMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
open NLARootSeedKrylovMachine
open scoped BigOperators

def descendingWords (s : MachineState) (j : ℕ) : ℂ :=
  readComplex s.memory (s.indices 26) (s.indices 0-1-j)-
    readComplex s.memory (s.indices 91050) (s.indices 0-1-j)

def rowWords (s : MachineState) (col : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (s.indices 0), descendingWords s j*
    readComplex s.memory (s.indices 30) (s.indices 0*j+col)

structure ForeignFrame (initial f : MachineState) : Prop where
  indices : ∀ i, 66800 ≤ i → f.indices i=initial.indices i
  reals : ∀ r, 10 ≤ r → f.registers r=initial.registers r

theorem ForeignFrame.trans {a b c : MachineState}
    (h : ForeignFrame a b) (g : ForeignFrame b c) : ForeignFrame a c :=
  ⟨fun i hi => (g.indices i hi).trans (h.indices i hi),
    fun r hr => (g.reals r hr).trans (h.reals r hr)⟩

theorem ForeignFrame.pc_transfer {a b : MachineState} (h : ForeignFrame a b) (pc : ℕ) :
    ForeignFrame a {b with pc:=pc} := ⟨h.indices,h.reals⟩

theorem setters_foreign (args : List Assignment) (hArgs : args ∈ [captureAssignments,capacityAssignments,differenceAssignments,reverseAssignments,transposeAssignments,productAssignments,copyAssignments,updateAssignments,restoreAssignments])
    (s : MachineState) : ForeignFrame s (run args s) :=
  ⟨fun i hi => setters_high args hArgs s i hi,
    fun r _ => congrFun (run_reals args s) r⟩

theorem Allocated.kernel {initial s f : MachineState}
    (h : Allocated initial s) (hf : KernelFrame s f) : Allocated initial f :=
  h.preserved (fun i hi _ => hf.indices i (by omega))

structure CommonData (initial f : MachineState) (last : ℕ) : Prop where
  allocated : Allocated initial f
  outside : ∀ addr, addr < differenceBase initial ∨ last ≤ addr → f.memory addr=initial.memory addr
  foreign : ForeignFrame initial f

theorem CommonData.pc_transfer {initial s : MachineState} {last : ℕ}
    (h : CommonData initial s last) (pc : ℕ) : CommonData initial {s with pc:=pc} last :=
  ⟨h.allocated.pc_transfer pc,h.outside,h.foreign.pc_transfer pc⟩

theorem CommonData.setup {initial s : MachineState} {last : ℕ}
    (h : CommonData initial s last) (args : List Assignment)
    (hArgs : args ∈ [differenceAssignments,reverseAssignments,transposeAssignments,productAssignments,copyAssignments,updateAssignments,restoreAssignments]) :
    CommonData initial (run args {s with pc:=0}) last := by
  constructor
  · exact setters_allocated (h.allocated.pc_transfer 0) args hArgs
  · simpa only [run_memory] using h.outside
  · exact (h.foreign.pc_transfer 0).trans (setters_foreign args (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hArgs ⊢
      tauto) {s with pc:=0})

theorem CommonData.after_kernel {initial s f : MachineState} {oldLast newLast target count : ℕ}
    (h : CommonData initial s oldLast) (hF : KernelFrame s f) (hSpan : SpanFrame s f target count)
    (hLast : oldLast ≤ newLast) (hStart : differenceBase initial ≤ target)
    (hEnd : target+2*count ≤ newLast) : CommonData initial f newLast := by
  constructor
  · exact h.allocated.kernel hF
  · intro addr ha
    have ho : addr < differenceBase initial ∨ oldLast ≤ addr := by
      rcases ha with ha|ha
      · exact Or.inl ha
      · exact Or.inr (by omega)
    have ht : addr < target ∨ target+2*count ≤ addr := by
      rcases ha with ha|ha
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    exact (hSpan addr ht).trans (h.outside addr ho)
  · exact h.foreign.trans ⟨fun i hi => hF.indices i (by omega),hF.reals⟩

theorem CommonData.read_initial {initial f : MachineState} {last : ℕ}
    (h : CommonData initial f last) (source count : ℕ)
    (hEnd : source+2*count ≤ differenceBase initial) (j : ℕ) (hj : j < count) :
    readComplex f.memory source j=readComplex initial.memory source j := by
  have h0 : source+2*j < differenceBase initial := by omega
  have h1 : source+2*j+1 < differenceBase initial := by omega
  simp only [readComplex,h.outside _ (Or.inl h0),h.outside _ (Or.inl h1)]

structure DifferenceData (initial f : MachineState)
    extends CommonData initial f (descendingBase initial) : Prop where
  values : ∀ j < initial.indices 0, readComplex f.memory (differenceBase initial) j=
    readComplex initial.memory (initial.indices 26) j-
      readComplex initial.memory (initial.indices 91050) j

structure DescendingData (initial f : MachineState)
    extends CommonData initial f (transposeBase initial) : Prop where
  values : ∀ j < initial.indices 0, readComplex f.memory (descendingBase initial) j=descendingWords initial j

structure TransposeData (initial f : MachineState)
    extends CommonData initial f (rowBase initial) : Prop where
  descending : ∀ j < initial.indices 0,
    readComplex f.memory (descendingBase initial) j=descendingWords initial j
  transpose : ∀ col < initial.indices 0, ∀ row < initial.indices 0,
    readComplex f.memory (transposeBase initial) (initial.indices 0*col+row)=
      readComplex initial.memory (initial.indices 30) (initial.indices 0*row+col)

structure RowData (initial f : MachineState)
    extends CommonData initial f (updatedBase initial) : Prop where
  values : ∀ col < initial.indices 0, readComplex f.memory (rowBase initial) col=rowWords initial col

structure CopyData (initial f : MachineState)
    extends CommonData initial f (workspaceEnd initial) : Prop where
  row : ∀ col < initial.indices 0, readComplex f.memory (rowBase initial) col=rowWords initial col
  copied : ∀ j < initial.indices 0*initial.indices 0,
    readComplex f.memory (updatedBase initial) j=readComplex initial.memory (initial.indices 16) j

structure FinalData (initial f : MachineState)
    extends CommonData initial f (workspaceEnd initial) : Prop where
  row : ∀ col < initial.indices 0, readComplex f.memory (rowBase initial) col=rowWords initial col
  updated : ∀ row < initial.indices 0, ∀ col < initial.indices 0,
    readComplex f.memory (updatedBase initial) (initial.indices 0*row+col)=
      readComplex initial.memory (initial.indices 16) (initial.indices 0*row+col)+
        if row=0 then rowWords initial col else 0

end NLARootSeedRowUpdateMachine
end
