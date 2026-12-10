module

public import SpectralRegularisation.Implementation.AdjugateVectorFrontWork
public import SpectralRegularisation.Implementation.AdjugateVectorContractWork

@[expose] public section

noncomputable section
namespace NLAAdjugateVectorExecution
open DeterministicSpectralRegularisation NLAAdjugateVectorProgram NLAAdjugateVectorLayout NLAAdjugateVectorFront NLAAdjugateVectorTail NLAAdjugateVectorMeaning NLAAdjugateMinorAlgebra

theorem vectorProgram_correct (k source output : ℕ) (s : MachineState)
 (hp : s.pc=0) (h0 : s.indices 0=k) (h15 : s.indices 15=source) (h16 : s.indices 16=output)
 (hSep : source+2*k*k≤output) :
 ∃ ticks t,execute vectorProgram ticks s=some t ∧ Halted vectorProgram t ∧
 ticks≤2000*(k+1)^5 ∧ NLAAdjugateVectorContract.Result k source output s t := by
 obtain ⟨tf,b,a,hef,hpc,htf,hAdj,hCache,hM,hMax,hiF,hrF⟩:=front_execute k source output s hp h0 h15 h16 hSep
 have hValid : 0<k → a.indices 1<k ∧ a.indices 2<k :=
  fun hk=>NLAAdjugateContract.selected_indices k source output s a hAdj hk
 obtain ⟨tt,t,het,hh,htt,hTail⟩:=tail_execute k output (a.indices 1) (a.indices 2) (a.indices 3) b hpc hCache hValid
 have hPrefix : ∀ x,x<rightBase k output → t.memory x=a.memory x := by
  intro x hx
  exact (hTail.memoryFrame x (Or.inl hx)).trans (congrFun hM x)
 have hTable : matrixWords t.memory output k=(matrixWords s.memory source k).adjugate :=
  (NLAAdjugateStateInvariant.matrixWords_of_prefix k output (rightBase k output) a.memory t.memory
   (adjugate_before_right k output) hPrefix).trans hAdj.table
 have hValue : ∀ q,q<k*k → readComplex t.memory output q=readComplex a.memory output q :=
  fun q hq=>adjugate_value_preserved k output q a.memory t.memory hq hPrefix
 have hMaximum : t.registers 0=a.registers 0:=hTail.maximum.trans hMax
 have hEnd : output≤rightBase k output ∧ rightBase k output≤vectorEnd k output := by
  have h:=adjugate_before_right k output
  simp only [vectorEnd,leftBase]
  omega
 refine ⟨tf+tt,t,?_,hh,whole_clock_bound k (tf+tt) (by omega),?_⟩
 · rw [execute_add,hef,Option.bind_some]
   exact het
 · refine ⟨hTail.order,hTail.adjugateBase,hTail.rightPointer,hTail.leftPointer,hTail.endPointer,
    hTable,?_,?_,?_,?_,?_,?_,?_⟩
   · intro hz
     obtain ⟨h1,h2,h3,hv⟩:=hAdj.empty hz
     exact ⟨hTail.selectedRow.trans h1,hTail.selectedCol.trans h2,hTail.flag.trans h3,hMaximum.trans hv⟩
   · intro hk
     obtain ⟨q,hq,hrow,hcol,hflag,hvalue,hmax,htie⟩:=hAdj.positive hk
     refine ⟨q,hq,hTail.selectedRow.trans hrow,hTail.selectedCol.trans hcol,hTail.flag.trans hflag,?_,?_,?_⟩
     · rw [hMaximum,hValue q hq]
       exact hvalue
     · intro p hp'
       rw [hValue p hp',hValue q hq]
       exact hmax p hp'
     · intro p hp' heq
       rw [hValue p hp',hValue q hq] at heq
       exact htie p hp' heq
   · intro i j hj
     have hcol : j.val=a.indices 2:=hj.trans hTail.selectedCol
     have h:=column_value k output (a.indices 2) i.val b.memory t.memory i.isLt hTail.column
     rw [hM,←hcol] at h
     exact h.trans (congrArg (fun M=>M i j) hAdj.table)
   · intro i j hi
     have hrow : i.val=a.indices 1:=hi.trans hTail.selectedRow
     have h:=row_value k output (a.indices 1) j.val b.memory t.memory j.isLt hTail.row
     rw [hM,←hrow] at h
     exact h.trans (congrArg (fun M=>M i j) hAdj.table)
   · intro x hx
     rcases hx with hx|hx
     · exact (hPrefix x (by omega)).trans (hAdj.memoryFrame x (Or.inl hx))
     · exact (hTail.memoryFrame x (Or.inr hx)).trans
        ((congrFun hM x).trans (hAdj.memoryFrame x (Or.inr (by change rightBase k output ≤ x;omega))))
   · intro i hi
     exact (hTail.indexFrame i hi).trans (hiF i hi)
   · intro i hi
     exact (hTail.realFrame i hi).trans (hrF i hi)

end NLAAdjugateVectorExecution
end
