module

public import SpectralRegularisation.Implementation.RootSeedHessenbergTraceHessenbergWork
public import SpectralRegularisation.Implementation.RootSeedHessenbergTraceProductsWork
public import SpectralRegularisation.Implementation.RootSeedHessenbergTraceFrameWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedHessenbergPair
open DeterministicSpectralRegularisation NLARootSeedHessenbergStep
open scoped Matrix.Norms.L2Operator

theorem outerProgram_hessenberg_correct (s : MachineState) (hpc : s.pc=0) (hn : 2 ≤ s.indices 0)
    (hHU : s.indices 16+2*(s.indices 0*s.indices 0) ≤ s.indices 15 ∨
      s.indices 15+2*(s.indices 0*s.indices 0) ≤ s.indices 16)
    (hHV : s.indices 17+2*(s.indices 0*s.indices 0) ≤ s.indices 15 ∨
      s.indices 15+2*(s.indices 0*s.indices 0) ≤ s.indices 17)
    (hUV : s.indices 17+2*(s.indices 0*s.indices 0) ≤ s.indices 16 ∨
      s.indices 16+2*(s.indices 0*s.indices 0) ≤ s.indices 17) :
    ∃(t : ℕ) (f : MachineState) (pairs : List (CMatrix (s.indices 0) × CMatrix (s.indices 0))),
      execute outerProgram t s=some f ∧ Halted outerProgram f ∧
      t ≤ 6+s.indices 0*s.indices 0*(180*s.indices 0+7*s.indices 18+231) ∧
      pairs.length<s.indices 0*s.indices 0 ∧ OuterFrame (s.indices 0) s f ∧
      hessenbergPrefix (matrixWords f.memory (f.indices 15) (s.indices 0)) (s.indices 0) ∧
      (∀e ∈ pairs, e.1*e.2=1 ∧ e.2*e.1=1 ∧ ‖e.1‖ ≤ 1 ∧ ‖e.2‖ ≤ 1+2*(1/2)^(s.indices 18)) ∧
      traceLeft pairs*traceRight pairs=1 ∧ traceRight pairs*traceLeft pairs=1 ∧
      matrixWords f.memory (f.indices 15) (s.indices 0)=
        traceLeft pairs*matrixWords s.memory (s.indices 15) (s.indices 0)*traceRight pairs ∧
      matrixWords f.memory (f.indices 16) (s.indices 0)=
        traceLeft pairs*matrixWords s.memory (s.indices 16) (s.indices 0) ∧
      matrixWords f.memory (f.indices 17) (s.indices 0)=
        matrixWords s.memory (s.indices 17) (s.indices 0)*traceRight pairs ∧
      (2*(1/2)^(s.indices 18) ≤ NLARootSeedProductBudget.seedEpsilon (s.indices 0) →
        ‖traceLeft pairs‖ ≤ 1 ∧ ‖traceRight pairs‖ ≤ (100:ℝ)/99) := by
  obtain ⟨k,t,f,he,hh,ht,hk,hTrace⟩:=outerProgram_correct s hpc hn hHU hHV hUV
  obtain ⟨h0,h15,h16,h17,h18,h19,h20,h21,hOne,hTwo⟩:=outer_initial_values s
  have hInitial:=outer_initial_frame s
  have hPrefix : hessenbergPrefix
      (matrixWords (outerInitialState s).memory ((outerInitialState s).indices 15) (s.indices 0))
      ((outerInitialState s).indices 19) := by
    rw [h19]
    intro row col hcol hrow
    omega
  have hClear : ∀row c : Fin (s.indices 0), c.val=(outerInitialState s).indices 19 →
      (outerInitialState s).indices 19+1<row.val → row.val<(outerInitialState s).indices 21 →
      matrixWords (outerInitialState s).memory ((outerInitialState s).indices 15) (s.indices 0) row c=0 := by
    intro row c hc hr hlt
    rw [h19] at hr
    rw [h21] at hlt
    omega
  have hHess:=pair_trace_hessenberg hTrace hPrefix hClear
  have hFrame:=(outer_initial_full_frame (s.indices 0) s).trans (pair_trace_frame hTrace)
  obtain ⟨pairs,hLen,hQual,hH,hU,hV⟩:=pair_trace_products hTrace
  have hQual' : ∀e ∈ pairs, e.1*e.2=1 ∧ e.2*e.1=1 ∧ ‖e.1‖ ≤ 1 ∧ ‖e.2‖ ≤ 1+2*(1/2)^(s.indices 18) := by
    intro e he
    simpa only [h18] using hQual e he
  have hInv:=trace_products_inverse pairs (fun e he => ⟨(hQual' e he).1,(hQual' e he).2.1⟩)
  have hCount : pairs.length<s.indices 0*s.indices 0:=by simpa only [hLen] using hk
  refine ⟨t,f,pairs,he,hh,ht,hCount,hFrame,hHess,hQual',hInv.1,hInv.2,?_,?_,?_,?_⟩
  · simpa only [hInitial.1,h15] using hH
  · simpa only [hInitial.1,h16] using hU
  · simpa only [hInitial.1,h17] using hV
  · intro heps
    exact trace_products_seed_bounds (by omega) pairs (Nat.le_of_lt hCount) _ heps hQual'

end NLARootSeedHessenbergPair
end
