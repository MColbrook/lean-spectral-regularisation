module

/- Attributed higher-client port of ReferenceCauchyPencilTableColumnsWork; original guarded
source SHA256 7fa7aeec4ab2afddb27db63056b48163d72356e21c868487f657aee1035caf5d. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilTableBodyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilTableColumns
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPolynomialDegree
open NLAFFTClientReferenceCauchyPencilTableProgram NLAFFTClientReferenceCauchyPencilTableData
open NLAFFTClientReferenceCauchyPencilTableTransitions NLAFFTClientReferenceCauchyPencilTableInvariant
open NLAFFTClientReferenceCauchyPencilTableBody

theorem column_step (radix n k row column lambda left right B : ℕ) (hRadix : 32≤radix)
    (original s : MachineState) (hp : s.pc=address radix 6)
    (h : Invariant radix n k lambda left right B (row*k+column) original s)
    (hRow : s.indices 43602=row) (hCol : s.indices 43603=column) (hr : row<k) (hc : column<k)
    (hLambda : lambda+2*n≤B) (hLeft : left+2*k*n≤B) (hRight : right+2*n*k≤B)
    (hNorm : ∀ i,i<n → ‖readComplex original.memory lambda i‖≤2) :
    ∃ ticks t,execute (tableProgram radix) ticks s=some t ∧ t.pc=address radix 6 ∧
      Invariant radix n k lambda left right B (row*k+(column+1)) original t ∧
      t.indices 43602=row ∧ t.indices 43603=column+1 ∧
      ticks≤NLAFFTClientReferenceCauchyPencilScalarEntry.clock radix n+3 := by
  let a : MachineState:={s with pc:=address radix 7}
  have hEnter:=column_enter radix n k lambda left right B column s hp h.cache hCol hc
  have hA:=pc_transfer radix n k lambda left right B (row*k+column) (address radix 7) original s h
  obtain ⟨tc,b,he,hpc,hb,hbr,hbc,htc⟩:=entry_execute radix n k row column lambda left right B
    hRadix original a rfl hA hRow hCol hr hc hLambda hLeft hRight hNorm
  let t:=countedLoopBump b 43603 43800 (address radix 6)
  have hBump:=bump_execute radix b hpc
  have ht : Invariant radix n k lambda left right B (row*k+(column+1)) original t := by
    have hx:=state_transfer radix n k lambda left right B (row*k+column+1) original b t hb
      (bump_cached radix n k lambda left right B b hb.cache) rfl
      (bump_other radix b 17 (by decide))
      (fun i hi=>bump_other radix b i (by omega)) (fun _ _=>rfl)
    simpa only [Nat.add_assoc] using hx
  refine ⟨1+tc+1,t,?_,rfl,ht,?_,bump_column radix n k lambda left right B column b hb.cache hbc,by omega⟩
  · rw [execute_add,execute_add,hEnter,Option.bind_some,he,Option.bind_some]
    exact hBump
  · exact (bump_other radix b 43602 (by decide)).trans hbr

end NLAFFTClientReferenceCauchyPencilTableColumns
