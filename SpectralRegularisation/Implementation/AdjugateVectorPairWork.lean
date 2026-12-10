module

public import SpectralRegularisation.Implementation.AdjugateVectorCopiesWork
public import SpectralRegularisation.Implementation.AdjugateVectorWordsWork

@[expose] public section

noncomputable section
namespace NLAAdjugateVectorPair
open DeterministicSpectralRegularisation NLAAdjugateVectorProgram NLAAdjugateVectorCache NLAAdjugateVectorLayout NLAAdjugateVectorCopies NLAAdjugateVectorWords

structure PairPost (k output row col flag : ℕ) (initial final : MachineState) : Prop where
 cached : Cached k output row col flag final
 column : ∀ i<k,∀ z<2,final.memory (rightBase k output+2*i+z)=initial.memory (output+2*(i*k+col)+z)
 row : ∀ j<k,∀ z<2,final.memory (leftBase k output+2*j+z)=initial.memory (output+2*(row*k+j)+z)
 memoryFrame : ∀ z,z<rightBase k output ∨ vectorEnd k output≤z → final.memory z=initial.memory z
 indexFrame : ∀ i,55100 ≤ i → final.indices i=initial.indices i
 realFrame : ∀ i,32 ≤ i → final.registers i=initial.registers i

theorem pair_execute (k output row col flag : ℕ) (s : MachineState)
 (hp : s.pc=address 4) (hc : Cached k output row col flag s)
 (hk : 0<k) (hrow : row<k) (hcol : col<k) :
 ∃ ticks t,execute vectorProgram ticks s=some t ∧ t.pc=address 8 ∧
 ticks≤40*k+82 ∧ PairPost k output row col flag s t := by
 obtain ⟨tc,a,hec,hpa,htc,hC,hca,hmC,hiC,hrC⟩:=column_copy k output row col flag s hp hc hk hcol
 obtain ⟨tr,t,her,hpt,htr,hR,hct,hmR,hiR,hrR⟩:=row_copy k output row col flag a hpa hca hrow
 have hCol:=copied_column k output col s.memory a.memory hC
 have hRow:=copied_row k output row a.memory t.memory hR
 have hOrder : rightBase k output≤leftBase k output ∧ leftBase k output≤vectorEnd k output := by
  simp only [leftBase,vectorEnd]
  omega
 refine ⟨tc+tr,t,?_,hpt,by omega,?_⟩
 · rw [execute_add,hec,Option.bind_some]
   exact her
 · refine ⟨hct,?_,?_,?_,?_,?_⟩
   · intro i hi z hz
     exact (hmR _ (Or.inl (column_word_before_left k output i z hi hz))).trans (hCol i hi z hz)
   · intro j hj z hz
     exact (hRow j hj z hz).trans
      (hmC _ (Or.inl (adjugate_word_before_right k output row j z hrow hj hz)))
   · intro z hz
     rcases hz with hz|hz
     · exact (hmR z (Or.inl (by omega))).trans (hmC z (Or.inl hz))
     · exact (hmR z (Or.inr hz)).trans (hmC z (Or.inr (by unfold leftBase vectorEnd at *;omega)))
   · intro i hi
     exact (hiR i hi).trans (hiC i hi)
   · intro i hi
     exact (hrR i hi).trans (hrC i hi)

end NLAAdjugateVectorPair
end
