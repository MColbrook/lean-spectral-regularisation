module

public import SpectralRegularisation.Implementation.ReferenceCauchyPencilEntryBodyWork
public import SpectralRegularisation.Implementation.ReferenceCauchyPencilEntryContractWork

@[expose] public section

/-! Physical sparse-entry frames. The source/output spans may be in either order; in
particular output can lie below reusable scratch. -/
noncomputable section
set_option autoImplicit false
namespace NLAReferenceCauchyPencilEntry
open DeterministicSpectralRegularisation NLAPolynomialDegree

theorem entryTargetAddress_eq (s : MachineState) (k row column table node : ℕ)
    (hk : s.indices 43001=k) (hr : s.indices 43002=row) (hc : s.indices 43003=column)
    (ht : s.indices 43005=table) (hn : s.indices 43010=node) (hTwo : s.indices 43009=2) :
    entryTargetAddress s=table+2*matrixEntryIndex k row column node := by
  simp only [entryTargetAddress,hk,hr,hc,ht,hn,hTwo,matrixEntryIndex]
  ring

theorem entryBody_table_frame (s : MachineState) (N k row column table node : ℕ)
    (hk : s.indices 43001=k) (hr : s.indices 43002=row) (hc : s.indices 43003=column)
    (ht : s.indices 43005=table) (hn : s.indices 43010=node)
    (hOne : s.indices 43008=1) (hTwo : s.indices 43009=2)
    (hNode : node<N) (hRow : row<k) (hColumn : column<k)
    (address : ℕ) (hOutside : address<table ∨ table+2*N*k*k≤address) :
    (entryAdvanced s).memory address=s.memory address := by
  have hIndex:=matrixEntryIndex_bound N k row column node hNode hRow hColumn
  have hTarget:=entryTargetAddress_eq s k row column table node hk hr hc ht hn hTwo
  have hEnd : table+2*matrixEntryIndex k row column node+1<table+2*N*k*k := by nlinarith
  apply entryBody_memory_frame s address
  · rw [hTarget]
    rcases hOutside with h|h <;> omega
  · rw [hTarget,hOne]
    rcases hOutside with h|h <;> omega

theorem entryBody_keeps_node (s : MachineState) (k row column table node other : ℕ)
    (hk : s.indices 43001=k) (hr : s.indices 43002=row) (hc : s.indices 43003=column)
    (ht : s.indices 43005=table) (hn : s.indices 43010=node)
    (hOne : s.indices 43008=1) (hTwo : s.indices 43009=2)
    (hPositive : 0<k) (hOther : other≠node) :
    readComplex (entryAdvanced s).memory table (matrixEntryIndex k row column other)=
      readComplex s.memory table (matrixEntryIndex k row column other) := by
  have hTarget:=entryTargetAddress_eq s k row column table node hk hr hc ht hn hTwo
  have hIndex : matrixEntryIndex k row column other≠matrixEntryIndex k row column node := by
    intro heq
    exact hOther (matrixEntryIndex_injective_node k row column other node hPositive heq)
  have hR : (entryAdvanced s).memory (table+2*matrixEntryIndex k row column other)=
      s.memory (table+2*matrixEntryIndex k row column other) := by
    apply entryBody_memory_frame
    · rw [hTarget];omega
    · rw [hTarget,hOne];omega
  have hI : (entryAdvanced s).memory (table+2*matrixEntryIndex k row column other+1)=
      s.memory (table+2*matrixEntryIndex k row column other+1) := by
    apply entryBody_memory_frame
    · rw [hTarget];omega
    · rw [hTarget,hOne];omega
  unfold readComplex
  rw [hR,hI]

theorem entryBody_keeps_source (s : MachineState) (N k row column values table node sourceNode : ℕ)
    (hk : s.indices 43001=k) (hr : s.indices 43002=row) (hc : s.indices 43003=column)
    (ht : s.indices 43005=table) (hn : s.indices 43010=node)
    (hOne : s.indices 43008=1) (hTwo : s.indices 43009=2)
    (hNode : node<N) (hRow : row<k) (hColumn : column<k) (hSource : sourceNode<N)
    (hSeparate : values+2*N≤table ∨ table+2*N*k*k≤values) :
    readComplex (entryAdvanced s).memory values sourceNode=readComplex s.memory values sourceNode := by
  have hR : (entryAdvanced s).memory (values+2*sourceNode)=s.memory (values+2*sourceNode) := by
    apply entryBody_table_frame s N k row column table node hk hr hc ht hn hOne hTwo hNode hRow hColumn
    rcases hSeparate with h|h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hI : (entryAdvanced s).memory (values+2*sourceNode+1)=s.memory (values+2*sourceNode+1) := by
    apply entryBody_table_frame s N k row column table node hk hr hc ht hn hOne hTwo hNode hRow hColumn
    rcases hSeparate with h|h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  unfold readComplex
  rw [hR,hI]

theorem entryBody_node_value (s : MachineState) (k row column values table node : ℕ)
    (hk : s.indices 43001=k) (hr : s.indices 43002=row) (hc : s.indices 43003=column)
    (hv : s.indices 43004=values) (ht : s.indices 43005=table) (hn : s.indices 43010=node)
    (hOne : s.indices 43008=1) (hTwo : s.indices 43009=2)
    (hZero : s.registers 0=0) (hDiag : s.registers 2=diagonalWord row column) :
    readComplex (entryAdvanced s).memory table (matrixEntryIndex k row column node)=
      (if row=column then 1 else 0)-readComplex s.memory values node := by
  have hTarget:=entryTargetAddress_eq s k row column table node hk hr hc ht hn hTwo
  have h:=entryBody_value s hOne hTwo hZero
  rw [hTarget,hv,hn,hDiag] at h
  have hDiagComplex : (⟨diagonalWord row column,0⟩:ℂ)=(if row=column then 1 else 0) := by
    by_cases hEqual : row=column <;> apply Complex.ext <;> simp [diagonalWord,hEqual]
  rw [hDiagComplex] at h
  simpa [readComplex] using h

end NLAReferenceCauchyPencilEntry
