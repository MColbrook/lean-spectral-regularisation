module

public import SpectralRegularisation.Implementation.RootSeedReductionSetupWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedReductionMachine
open DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator

theorem outer_correct_fixed {n : ℕ} (s : MachineState) (hCount : s.indices 0=n)
    (hpc : s.pc=0) (hn : 2 ≤ n)
    (hHU : s.indices 16+2*(n*n) ≤ s.indices 15 ∨ s.indices 15+2*(n*n) ≤ s.indices 16)
    (hHV : s.indices 17+2*(n*n) ≤ s.indices 15 ∨ s.indices 15+2*(n*n) ≤ s.indices 17)
    (hUV : s.indices 17+2*(n*n) ≤ s.indices 16 ∨ s.indices 16+2*(n*n) ≤ s.indices 17) :
    ∃(t : ℕ) (f : MachineState) (pairs : List (CMatrix n × CMatrix n)),
      execute NLARootSeedHessenbergPair.outerProgram t s=some f ∧
      Halted NLARootSeedHessenbergPair.outerProgram f ∧
      t ≤ 6+n*n*(180*n+7*s.indices 18+231) ∧ pairs.length < n*n ∧
      NLARootSeedHessenbergPair.OuterFrame n s f ∧
      NLARootSeedHessenbergStep.hessenbergPrefix (NLARootSeedHessenbergPair.matrixWords f.memory (f.indices 15) n) n ∧
      (∀e ∈ pairs, e.1*e.2=1 ∧ e.2*e.1=1 ∧ ‖e.1‖ ≤ 1 ∧ ‖e.2‖ ≤ 1+2*(1/2)^(s.indices 18)) ∧
      NLARootSeedHessenbergPair.traceLeft pairs*NLARootSeedHessenbergPair.traceRight pairs=1 ∧
      NLARootSeedHessenbergPair.traceRight pairs*NLARootSeedHessenbergPair.traceLeft pairs=1 ∧
      NLARootSeedHessenbergPair.matrixWords f.memory (f.indices 15) n=
        NLARootSeedHessenbergPair.traceLeft pairs*NLARootSeedHessenbergPair.matrixWords s.memory (s.indices 15) n*
          NLARootSeedHessenbergPair.traceRight pairs ∧
      NLARootSeedHessenbergPair.matrixWords f.memory (f.indices 16) n=
        NLARootSeedHessenbergPair.traceLeft pairs*NLARootSeedHessenbergPair.matrixWords s.memory (s.indices 16) n ∧
      NLARootSeedHessenbergPair.matrixWords f.memory (f.indices 17) n=
        NLARootSeedHessenbergPair.matrixWords s.memory (s.indices 17) n*NLARootSeedHessenbergPair.traceRight pairs ∧
      (2*(1/2)^(s.indices 18) ≤ NLARootSeedProductBudget.seedEpsilon n →
        ‖NLARootSeedHessenbergPair.traceLeft pairs‖ ≤ 1 ∧ ‖NLARootSeedHessenbergPair.traceRight pairs‖ ≤ (100:ℝ)/99) :=by
  subst n
  exact NLARootSeedHessenbergPair.outerProgram_hessenberg_correct s hpc hn hHU hHV hUV

theorem prefix_upperHessenberg {n : ℕ} (H : CMatrix n)
    (h : NLARootSeedHessenbergStep.hessenbergPrefix H n) : NLARootSeedKrylov.upperHessenberg H :=by
  intro row col hbelow
  exact h row col col.isLt hbelow

def reductionClock (n bits : ℕ) : ℕ := 500*(n+1)^3+7*n*n*bits

theorem reduction_clock_bound (n bits tOuter tc : ℕ)
    (ho : tOuter ≤ 6+n*n*(180*n+7*bits+231)) (hc : tc ≤ 220*(n+1)^3) :
    10+1+tOuter+1+6+1+tc+1+9+1 ≤ reductionClock n bits :=by
  calc
    _ ≤ 10+1+(6+n*n*(180*n+7*bits+231))+1+6+1+(220*(n+1)^3)+1+9+1 :=by omega
    _ ≤ reductionClock n bits :=by
      let T:=10+1+(6+n*n*(180*n+7*bits+231))+1+6+1+(220*(n+1)^3)+1+9+1
      calc
        T ≤ T+(100*n*n*n+609*n*n+840*n+244) :=Nat.le_add_right _ _
        _=reductionClock n bits :=by dsimp [T,reductionClock];ring

end NLARootSeedReductionMachine
end
