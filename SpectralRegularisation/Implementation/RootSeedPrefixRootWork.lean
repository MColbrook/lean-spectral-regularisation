module

public import SpectralRegularisation.Implementation.RootSeedPrefixJitterWork

@[expose] public section

/-! Complete actual initialized prefix through the second diagonal jitter.
One fixed coefficient implementation and one composed program are chosen
before all inputs. The caller supplies only raw initial n/A/delta and the
paper's domain assumptions; every intermediate certificate is derived. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrefixRoot
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
  NLARootSeedPrefixProgram NLARootSeedTriangularJoin
open scoped Matrix.Norms.L2Operator

theorem result_pc_transfer {q R : ℕ} {initial coefficient s : MachineState}
    (h : NLARootSeedPrefixJitter.Result q R initial coefficient s) (pc : ℕ) :
    NLARootSeedPrefixJitter.Result q R initial coefficient {s with pc:=pc} := by
  have hf : NLARootSeedPrefixTargetData.Frame s {s with pc:=pc} :=
    ⟨fun _ _ => rfl,rfl,fun _ _ => rfl,le_refl _⟩
  have hParent := h.toUWT.transfer hf rfl rfl rfl
  exact ⟨hParent,h.shifted_span,h.values_span,h.shifted_upper,h.shifted_norm,h.shift_error,
    h.values_diagonal,h.injective,h.gap,h.charpoly⟩

theorem seedPrefixProgram_correct (q R : ℕ) (C : ℝ) (code : Program) (hSpec : CoefficientSpec q R C code)
    (initial : MachineState) (hp : initial.pc=0) (hn : 2 ≤ initial.indices 0)
    (hd : 0 < initial.registers 89) (hu : initial.registers 89 ≤ 1)
    (hA : ‖NLARootSeedInitializedMachine.inputMatrix initial‖ ≤ 1) :
    ∃ ticks coefficient final,execute (seedPrefixProgram code) ticks initial=some final ∧
      Halted (seedPrefixProgram code) final ∧ final.pc=size code ∧
      (ticks:ℝ) ≤ timeBudget q R C initial ∧ NLARootSeedPrefixJitter.Result q R initial coefficient final := by
  obtain ⟨ticks1,coefficient,state1,hTrace1,hClock1,h1⟩ :=
    NLARootSeedPrefixCoefficientTarget.coefficient_target_correct q R C code hSpec initial hp hn hd hu hA
  obtain ⟨ticks2,state2,he2,hh2,hClock2,h2⟩ := NLARootSeedPrefixF.f_correct q R initial coefficient state1 h1
  obtain ⟨ticks3,state3,he3,hh3,hClock3,h3⟩ := NLARootSeedPrefixUWT.uwt_correct q R initial coefficient state2 hu h2
  obtain ⟨ticks4,state4,he4,hh4,hClock4,h4⟩ := NLARootSeedPrefixJitter.jitter_correct q R initial coefficient state3 hd hu h3
  have hTail : ChainExecution [NLASeedEigenvectorDirectProgram.eigenvectorProgram,
      NLARootSeedTriangularProgram.triangularProgram,NLASeedTriangularJitterAllocatedProgram.triangularJitterProgram]
      state1 (ticks2+1+(ticks3+1+(ticks4+1+0))) state4 :=
    .cons _ _ state1 state2 state4 ticks2 _ he2 hh2
      (.cons _ _ state2 state3 state4 ticks3 _ he3 hh3
        (.cons _ [] state3 state4 state4 ticks4 0 he4 hh4 (.nil state4)))
  let ticks:=ticks1+(ticks2+1+(ticks3+1+(ticks4+1+0)))
  have hTrace : ChainExecution (sources code) initial ticks state4 := chain_append hTrace1 _ state4 _ hTail
  let final:={state4 with pc:=size code}
  have hNat : ticks2+ticks3+ticks4+3 ≤
      1200*(initial.indices 0+1)^3+200*(initial.indices 0+1)^2+3 := by omega
  have hReal : ((ticks2+ticks3+ticks4+3:ℕ):ℝ) ≤
      ((1200*(initial.indices 0+1)^3+200*(initial.indices 0+1)^2+3:ℕ):ℝ) := by exact_mod_cast hNat
  have hTicks : ticks=ticks1+(ticks2+ticks3+ticks4+3) := by dsimp only [ticks];omega
  refine ⟨ticks,coefficient,final,chain_executes code hTrace hp,prefix_halted code final rfl,rfl,?_,result_pc_transfer h4 _⟩
  rw [hTicks,Nat.cast_add]
  unfold timeBudget
  push_cast at hClock1 hReal ⊢
  linarith

theorem exists_fixed_seed_prefix :
    ∃ q R C code,2 ≤ q ∧ q*q ≤ R ∧ 0 < C ∧
      ∀ initial : MachineState,initial.pc=0 → 2 ≤ initial.indices 0 →
        0 < initial.registers 89 → initial.registers 89 ≤ 1 →
        ‖NLARootSeedInitializedMachine.inputMatrix initial‖ ≤ 1 →
        ∃ ticks coefficient final,execute (seedPrefixProgram code) ticks initial=some final ∧
          Halted (seedPrefixProgram code) final ∧ final.pc=size code ∧
          (ticks:ℝ) ≤ timeBudget q R C initial ∧ NLARootSeedPrefixJitter.Result q R initial coefficient final := by
  obtain ⟨q,R,C,code,hq,hR,hC,hSpec⟩ := exists_coefficient_spec
  exact ⟨q,R,C,code,hq,hR,hC,fun initial hp hn hd hu hA => seedPrefixProgram_correct q R C code hSpec initial hp hn hd hu hA⟩

end NLARootSeedPrefixRoot
end
