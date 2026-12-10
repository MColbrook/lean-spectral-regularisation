module

public import SpectralRegularisation.Implementation.AdjugateStateInvariantWork

@[expose] public section

noncomputable section
namespace NLAAdjugateInnerProgress
open DeterministicSpectralRegularisation NLAAdjugateProgram NLAAdjugateCache NLAAdjugateLayout
open NLAAdjugateMinorAlgebra NLAAdjugateAlgebra NLAAdjugateEntry NLAAdjugateStateInvariant

theorem inner_step (k source output row col : ℕ) (initial s : MachineState)
 (hp : s.pc=address 5) (h : InnerInvariant k source output initial row col s)
 (hk : 0<k) (hr : row<k) (hc : col<k) (hSep : source+2*k*k ≤ output) :
 ∃ ticks final,execute adjugateProgram ticks s=some final ∧ final.pc=address 4 ∧
 ticks ≤ 100*(k+1)^2+200*k^3+21 ∧
 InnerInvariant k source output initial row (col+1) final := by
 obtain ⟨ticks,t,he,hpc,ht,hs,hWord,hPhysical,hFrame,hCol,hCur,hFlip,hIndices,hReals⟩:=
  entry_execute k source output row col s hp h.static h.rowCounter h.colCounter h.cursor
   h.colSign h.zero hk hr hc hSep
 have hSource : matrixWords s.memory source k=matrixWords initial.memory source k :=
  matrixWords_of_prefix k source output initial.memory s.memory hSep
   (fun x hx=>h.memoryFrame x (Or.inl hx))
 rw [hSource] at hWord
 refine ⟨ticks,t,he,hpc,ht,?_⟩
 refine ⟨hs,?_,hCol,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · exact (hIndices _ (by decide) (by decide) (by decide)).trans h.rowCounter
 · omega
 · exact (hReals _ (by decide) (by decide)).trans h.rowSign
 · calc
    t.registers 33= -s.registers 33 := hFlip
    _= -((-1:ℝ)^(row+col)) := by rw [h.colSign]
    _= (-1:ℝ)^(row+(col+1)) := column_sign_next row col
 · exact (hReals _ (by decide) (by decide)).trans h.zero
 · intro i j hLex
   by_cases hOld : i.val<row ∨ (i.val=row ∧ j.val<col)
   · have hPast:=index_left_of_lex k row col i j hOld
     have hBound:=entry_before_minor k output i j
     have h0:=hPhysical (output+2*(i.val*k+j.val)) (by omega) (Or.inl (by omega))
     have h1:=hPhysical (output+2*(i.val*k+j.val)+1) (by omega) (Or.inl (by omega))
     have hw : readComplex t.memory output (i.val*k+j.val)=readComplex s.memory output (i.val*k+j.val) :=
      Complex.ext h0 h1
     exact hw.trans (h.completed i j hOld)
   · have hI : i.val=row := by omega
     have hJ : j.val=col := by omega
     have hIfin : i=(⟨row,hr⟩:Fin k) := Fin.ext hI
     have hJfin : j=(⟨col,hc⟩:Fin k) := Fin.ext hJ
     rw [hIfin,hJfin]
     exact hWord
 · intro x hx
   exact (hFrame x hx).trans (h.memoryFrame x hx)
 · intro i hi
   exact (hIndices i (by omega) (by omega) (by omega)).trans (h.indexFrame i hi)
 · intro i hi
   exact (hReals i (by omega) (by omega)).trans (h.realFrame i hi)

end NLAAdjugateInnerProgress
end
