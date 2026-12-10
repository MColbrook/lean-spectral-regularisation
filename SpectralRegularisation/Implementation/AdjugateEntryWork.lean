module

public import SpectralRegularisation.Implementation.AdjugateMinorCalleeWork
public import SpectralRegularisation.Implementation.AdjugateDeterminantCalleeWork
public import SpectralRegularisation.Implementation.AdjugateStoreCalleeWork
public import SpectralRegularisation.Implementation.AdjugateMaximumAlgebraWork

@[expose] public section

noncomputable section
namespace NLAAdjugateEntry
open DeterministicSpectralRegularisation NLAAdjugateProgram NLAAdjugateCache NLAAdjugateLayout
open NLAAdjugateMinorAlgebra NLAAdjugateAlgebra NLAAdjugateScalarStages
open NLAAdjugateMinorCallee NLAAdjugateDeterminantCallee NLAAdjugateStoreCallee

theorem entry_execute (k source output row col : ℕ) (s : MachineState)
 (hp : s.pc=address 5) (h : StaticCache k source output s)
 (hrow : s.indices 54004=row) (hcol : s.indices 54005=col)
 (hcursor : s.indices 54013=output+2*(row*k+col))
 (hSign : s.registers 33=(-1:ℝ)^(row+col)) (hZero : s.registers 34=0)
 (hk : 0<k) (hr : row<k) (hc : col<k) (hSep : source+2*k*k ≤ output) :
 ∃ ticks final,execute adjugateProgram ticks s=some final ∧ final.pc=address 4 ∧
 ticks ≤ 100*(k+1)^2+200*k^3+21 ∧ StaticCache k source output final ∧
 readComplex final.memory output (row*k+col)=
  (matrixWords s.memory source k).adjugate ⟨row,hr⟩ ⟨col,hc⟩ ∧
 (∀ x,x<minorBase k output → (x<output+2*(row*k+col) ∨ output+2*(row*k+col)+2 ≤ x) →
  final.memory x=s.memory x) ∧
 (∀ x,x<output ∨ workspaceEnd k output ≤ x → final.memory x=s.memory x) ∧
 final.indices 54005=col+1 ∧ final.indices 54013=output+2*(row*k+col)+2 ∧
 final.registers 33= -s.registers 33 ∧
 (∀ i,54000 ≤ i → i≠54005 → i≠54013 → final.indices i=s.indices i) ∧
 (∀ i,32 ≤ i → i≠33 → final.registers i=s.registers i) := by
 obtain ⟨tm,m,hem,hpm,htm,hcm,hminor,hfm,him,hrm⟩:=
  minor_stage k source output row col s hp h hrow hcol hk hr hc hSep
 obtain ⟨td,d,hed,hpd,htd,hcd,hdet,hfd,hid,hrd⟩:=determinant_stage k source output m hpm hcm hk
 have hdZero : d.registers 34=0 := (hrd _ (by decide)).trans ((hrm _ (by decide)).trans hZero)
 obtain ⟨final,hes,hps,hcf,hstored,hfs,hCol,hCur,hFlip,his,hrs⟩:=store_stage k source output d hpd hcd hdZero
 have hdCursor : d.indices 54013=output+2*(row*k+col) :=
  (hid _ (by decide)).trans ((him _ (by decide)).trans hcursor)
 have hdCol : d.indices 54005=col := (hid _ (by decide)).trans ((him _ (by decide)).trans hcol)
 have hdSign : d.registers 33=(-1:ℝ)^(row+col) :=
  (hrd _ (by decide)).trans ((hrm _ (by decide)).trans hSign)
 have hdValue : (⟨d.registers 8,d.registers 9⟩:ℂ)=(minorWords s.memory source (k-1) col row).det :=
  hdet.trans (congrArg Matrix.det hminor)
 have hSigned : writtenValue d=(-1:ℂ)^(col+row)*(minorWords s.memory source (k-1) col row).det := by
  unfold writtenValue
  rw [hdSign,signed_value,hdValue]
 have hEntry : readComplex final.memory output (row*k+col)=
  (matrixWords s.memory source k).adjugate ⟨row,hr⟩ ⟨col,hc⟩ := by
  rw [hdCursor,NLAAdjugateMinorInvariant.readComplex_shift] at hstored
  simp only [Nat.add_zero] at hstored
  exact hstored.trans (hSigned.trans (cofactor_entry s.memory source k hk ⟨row,hr⟩ ⟨col,hc⟩).symm)
 have hEnd : output+2*(row*k+col)+2 ≤ minorBase k output := by
  have hi:=NLAAdjugateMaximumAlgebra.matrix_index_lt k (⟨row,hr⟩:Fin k) (⟨col,hc⟩:Fin k)
  simp only [Fin.val_mk] at hi
  unfold minorBase
  nlinarith
 have hex : execute adjugateProgram (tm+(td+9)) s=some final := by
  rw [execute_add,hem,Option.bind_some,execute_add,hed,Option.bind_some]
  exact hes
 refine ⟨tm+(td+9),final,hex,hps,by omega,hcf,hEntry,?_,?_,?_,?_,?_,?_,?_⟩
 · intro x hx hout
   have hs : x<d.indices 54013 ∨ d.indices 54013+2 ≤ x := by simpa only [hdCursor] using hout
   have hd : x<determinantBase k output := by unfold determinantBase;omega
   exact (hfs x hs).trans ((hfd x (Or.inl hd)).trans (hfm x (Or.inl hx)))
 · intro x hx
   have hom : output ≤ minorBase k output := by unfold minorBase;omega
   have hmd : minorBase k output ≤ determinantBase k output := by unfold determinantBase;omega
   have hde : determinantBase k output ≤ workspaceEnd k output := by unfold workspaceEnd;omega
   rcases hx with hx|hx
   · have hs : x<d.indices 54013 := by rw [hdCursor];omega
     exact (hfs x (Or.inl hs)).trans
      ((hfd x (Or.inl (by omega))).trans (hfm x (Or.inl (by omega))))
   · have hs : d.indices 54013+2 ≤ x := by rw [hdCursor];omega
     exact (hfs x (Or.inr hs)).trans
      ((hfd x (Or.inr hx)).trans (hfm x (Or.inr (by omega))))
 · simpa only [hdCol] using hCol
 · simpa only [hdCursor] using hCur
 · have h33 : d.registers 33=s.registers 33 := (hrd _ (by decide)).trans (hrm _ (by decide))
   simpa only [h33] using hFlip
 · intro i hi hI hJ
   exact (his i hI hJ).trans ((hid i hi).trans (him i hi))
 · intro i hi hI
   exact (hrs i (by omega) (by omega) hI).trans ((hrd i hi).trans (hrm i hi))

end NLAAdjugateEntry
end
