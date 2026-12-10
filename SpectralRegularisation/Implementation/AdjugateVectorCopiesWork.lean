module

public import SpectralRegularisation.Implementation.AdjugateVectorCopyWork

@[expose] public section

noncomputable section
namespace NLAAdjugateVectorCopies
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAAdjugateVectorProgram NLAAdjugateVectorCache NLAAdjugateVectorStage NLAAdjugateVectorLayout NLAAdjugateVectorCopy
open NLAStridedRowCopyData

theorem column_copy (k output row col flag : ℕ) (s : MachineState)
 (hp : s.pc=address 4) (hc : Cached k output row col flag s) (hk : 0<k) (hcol : col<k) :
 ∃ ticks t,execute vectorProgram ticks s=some t ∧ t.pc=address 6 ∧ ticks≤28*k+33 ∧
 Copied s.memory t.memory k 1 (columnSource output col) (rightBase k output) k 1 ∧
 Cached k output row col flag t ∧
 (∀ z,z<rightBase k output ∨ rightBase k output+2*k≤z → t.memory z=s.memory z) ∧
 (∀ i,55100 ≤ i → t.indices i=s.indices i) ∧
 (∀ i,32 ≤ i → t.registers i=s.registers i) := by
 have ha:=column_ready k output row col flag {s with pc:=0} (cached_pc k output row col flag 0 s hc)
 have hsep:=column_coarse_separated k output col hk hcol
 have h:=configured_copy 4 5 6 k output row col flag k 1 k 1
  (columnSource output col) (rightBase k output) columnAssignments (by simp)
  (by decide) (by decide) rfl rfl s hp hc ha (by omega) (by omega) (Or.inl hsep)
 obtain ⟨ticks,t,he,hpc,ht,hcopy,hcache,hframe,hi,hr⟩:=h
 refine ⟨ticks,t,he,hpc,?_,hcopy,hcache,?_,hi,hr⟩
 · simp only [columnAssignments,List.length_cons,List.length_nil] at ht
   omega
 · simpa [Nat.mul_comm] using hframe

theorem row_copy (k output row col flag : ℕ) (s : MachineState)
 (hp : s.pc=address 6) (hc : Cached k output row col flag s) (hrow : row<k) :
 ∃ ticks t,execute vectorProgram ticks s=some t ∧ t.pc=address 8 ∧ ticks≤12*k+49 ∧
 Copied s.memory t.memory k k (rowSource k output row) (leftBase k output) 1 k ∧
 Cached k output row col flag t ∧
 (∀ z,z<leftBase k output ∨ leftBase k output+2*k≤z → t.memory z=s.memory z) ∧
 (∀ i,55100 ≤ i → t.indices i=s.indices i) ∧
 (∀ i,32 ≤ i → t.registers i=s.registers i) := by
 have ha:=row_ready k output row col flag {s with pc:=0} (cached_pc k output row col flag 0 s hc)
 have hsep:=row_coarse_separated k output row hrow
 have h:=configured_copy 6 7 8 k output row col flag 1 k k k
  (rowSource k output row) (leftBase k output) rowAssignments (by simp)
  (by decide) (by decide) rfl rfl s hp hc ha (by omega) (by omega) (Or.inl hsep)
 obtain ⟨ticks,t,he,hpc,ht,hcopy,hcache,hframe,hi,hr⟩:=h
 refine ⟨ticks,t,he,hpc,?_,hcopy,hcache,?_,hi,hr⟩
 · simp only [rowAssignments,List.length_cons,List.length_nil] at ht
   omega
 · simpa [Nat.mul_comm] using hframe

end NLAAdjugateVectorCopies
end
