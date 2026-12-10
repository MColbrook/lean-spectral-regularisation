module

public import SpectralRegularisation.Implementation.AdjugateVectorMeaningWork
public import SpectralRegularisation.Implementation.AdjugateVectorTailWork

@[expose] public section

noncomputable section
namespace NLAAdjugateVectorContract
open DeterministicSpectralRegularisation NLAAdjugateMinorAlgebra NLAAdjugateLayout NLAAdjugateVectorLayout

structure Result (k source output : ℕ) (initial final : MachineState) : Prop where
 order : final.indices 0=k
 outputBase : final.indices 15=output
 rightPointer : final.indices 16=rightBase k output
 leftPointer : final.indices 17=leftBase k output
 endPointer : final.indices 18=vectorEnd k output
 table : matrixWords final.memory output k=(matrixWords initial.memory source k).adjugate
 empty : k=0 → final.indices 1=0 ∧ final.indices 2=0 ∧ final.indices 3=0 ∧ final.registers 0=0
 positive : 0<k → ∃ q,q<k*k ∧ final.indices 1=q/k ∧ final.indices 2=q%k ∧ final.indices 3=1 ∧
  final.registers 0=Complex.normSq (readComplex final.memory output q) ∧
  (∀ p<k*k,‖readComplex final.memory output p‖ ≤ ‖readComplex final.memory output q‖) ∧
  (∀ p<k*k,‖readComplex final.memory output p‖=‖readComplex final.memory output q‖ → q ≤ p)
 column : ∀ i j : Fin k,j.val=final.indices 2 →
  readComplex final.memory (rightBase k output) i.val=(matrixWords initial.memory source k).adjugate i j
 row : ∀ i j : Fin k,i.val=final.indices 1 →
  readComplex final.memory (leftBase k output) j.val=(matrixWords initial.memory source k).adjugate i j
 memoryFrame : ∀ x,x<output ∨ vectorEnd k output ≤ x → final.memory x=initial.memory x
 indexFrame : ∀ i,55100 ≤ i → final.indices i=initial.indices i
 realFrame : ∀ i,41 ≤ i → final.registers i=initial.registers i

theorem source_preserved (k source output : ℕ) (initial final : MachineState)
 (h : Result k source output initial final) (hSep : source+2*k*k ≤ output) :
 matrixWords final.memory source k=matrixWords initial.memory source k :=
 NLAAdjugateStateInvariant.matrixWords_of_prefix k source output initial.memory final.memory hSep
  (fun x hx=>h.memoryFrame x (Or.inl hx))

theorem selected_indices (k source output : ℕ) (initial final : MachineState)
 (h : Result k source output initial final) (hk : 0<k) : final.indices 1<k ∧ final.indices 2<k := by
 obtain ⟨q,hq,hrow,hcol,hflag,hvalue,hmax,htie⟩:=h.positive hk
 rw [hrow,hcol]
 exact ⟨(NLAAdjugateMaximumAlgebra.flattened_indices k q hk hq).1,
  (NLAAdjugateMaximumAlgebra.flattened_indices k q hk hq).2.1⟩

theorem selected_normSq_max (k source output : ℕ) (initial final : MachineState)
 (h : Result k source output initial final) (hk : 0<k) :
 ∀ i j : Fin k,Complex.normSq ((matrixWords initial.memory source k).adjugate i j) ≤ final.registers 0 := by
 obtain ⟨q,hq,hrow,hcol,hflag,hvalue,hmax,htie⟩:=h.positive hk
 intro i j
 have hw : readComplex final.memory output (i.val*k+j.val)=(matrixWords initial.memory source k).adjugate i j :=
  congrArg (fun M=>M i j) h.table
 have hn:=hmax (i.val*k+j.val) (NLAAdjugateMaximumAlgebra.matrix_index_lt k i j)
 have hs:=NLAAdjugateMaximumAlgebra.normSq_mono hn
 rw [hw,←hvalue] at hs
 exact hs

end NLAAdjugateVectorContract
end
