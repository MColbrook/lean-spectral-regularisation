module

public import SpectralRegularisation.Implementation.RootSeedNormalizedRootCacheWork
public import SpectralRegularisation.Implementation.RootSeedNormalizedRootCompileWork
public import SpectralRegularisation.Implementation.RootSeedActualRootBoundsWork
public import SpectralRegularisation.Implementation.RootFiniteAssemblyWork

@[expose] public section

/-! Actual normalization, recursive solving, complex rescaling, and metadata
restoration, with all six executions supplied by their checked programs.
The input is ordinary polynomial coefficient memory. Returned nodes, their
coefficient error and their norm bound are conclusions, never trace inputs. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedNormalizedRootExecution
open Polynomial DeterministicSpectralRegularisation NLANaturalIndexCode
  NLAUniformMatrixScheduler NLARootSeedNormalizedRootProgram NLARootSeedNormalizedRootCache
  NLARootResidualCover NLARootCircleNormalizationMath NLAPolynomialDegree
open scoped BigOperators

structure Result (n bits : ℕ) (p : ℂ[X]) (initial final : MachineState) : Prop where
  dimension : final.indices 0=n
  precision : final.indices 4500=bits
  metadata : ∀ i,15 ≤ i → i ≤ 30 → final.indices i=initial.indices i
  output : final.indices 91051=NLARootCirclePreparationProgram.workspaceEnd 2 n (initial.indices 31)
  frontier : final.indices 31=final.indices 91051+2*n
  nodes : ∃ values : Fin n → ℂ,
    (∀ j (hj : j < n),readComplex final.memory (final.indices 91051) j=2*values ⟨j,hj⟩) ∧
    (∀ i,‖2*values i‖ ≤ 5/2) ∧
    coefficientNorm (p-(∏ i,(X-C (2*values i)))) ≤ (2:ℝ)^n*(1/2:ℝ)^bits
  memory_prefix : ∀ x,x < initial.indices 31 → final.memory x=initial.memory x
  index_frame : ∀ i,40000 ≤ i → i ≠ 91051 → (i < 93000 ∨ 93100 ≤ i) →
    final.indices i=initial.indices i
  real_frame : ∀ i,6200 ≤ i → final.registers i=initial.registers i

theorem seedRootProgram_correct (n bits : ℕ) (hn : 0 < n) (hb : 3*n+1 ≤ bits)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=n)
    (hu : ∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 2)
    (initial : MachineState) (hpc : initial.pc=0)
    (hN : initial.indices 0=n) (hBits : initial.indices 4500=bits)
    (hSep : initial.indices 26+2*(n+1) ≤ initial.indices 31)
    (hWords : ∀ j < n+1,readComplex initial.memory (initial.indices 26) j=p.coeff j) :
    ∃ ticks final,execute seedRootProgram ticks initial=some final ∧ Halted seedRootProgram final ∧
      final.pc=size ∧ Result n bits p initial final ∧
      (ticks:ℝ) ≤ (NLARootCirclePreparationExecution.preparationClock 2 n:ℝ)+
        NLARootRecursionLogBudget.rootCoefficient*NLARootRecursionPositiveMass.weight n*
          (NLARootRecursionLogSize.inputLog n bits
            (NLARootCirclePreparationProgram.workspaceEnd 2 n (initial.indices 31)):ℝ)^12+
        11*(n:ℝ)+77 := by
  have hInit : {initial with pc:=0}=initial := by rw [←hpc]
  let a := run saveAssignments {initial with pc:=0}
  obtain ⟨heA,hhA,hpA⟩ := program_correct saveAssignments {initial with pc:=0} rfl
  have haEq : a=run saveAssignments initial := by dsimp [a]; rw [hInit]
  have ca : Cache n bits initial a := by rw [haEq]; exact save_cache n bits initial hN hBits
  have hmA : a.memory=initial.memory := run_memory saveAssignments {initial with pc:=0}
  obtain ⟨hA0,hA15,hA17,hA93000,hA93031,hA93045,hA93090⟩ := save_values {initial with pc:=0}
  obtain ⟨tn,b,heB,hhB,hpB,htB,hB0,hB15,hB17,hB33513,hB5,hBfresh,hBPmonic,hBPdegree,hBPunit,
    hBwords,hmB,hiB,hrB⟩ := NLARootChildNormalization.normalizationProgram_correct
      2 n (initial.indices 26) (initial.indices 31) (by decide) p hp hd hu hSep
      {a with pc:=0} rfl (hA0.trans hN) hA15 hA17
      (by intro j hj; change readComplex a.memory _ j=p.coeff j; rw [hmA]; exact hWords j hj)
  have hBindex (i : ℕ) (hi : 40000 ≤ i) : b.indices i=a.indices i := by
    apply hiB i (by omega)
    simp only [NLARootChildNormalization.privateIndices,NLARootCirclePreparationData.indexScratch,
      List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or]
    omega
  have cb : Cache n bits initial b := ca.transfer (by intro i hi lo h40 h41; exact hBindex i (by omega))
  have hBBits : b.indices 4500=bits := by
    have h1 : b.indices 4500=a.indices 4500 := hiB 4500 (by decide) (by decide)
    have h2 : a.indices 4500=initial.indices 4500 := by
      apply run_index_outside
      intro v hv
      simp only [saveAssignments,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [destination] <;> decide
    exact h1.trans (h2.trans hBits)
  let arena := NLARootCirclePreparationProgram.workspaceEnd 2 n (initial.indices 31)
  have hOldArena : initial.indices 31 ≤ arena := by change _ ≤ _ at hBfresh; rw [hB17] at hBfresh; omega
  obtain ⟨tr,c,heC,hhC,hpost,hC19,hC20,hC5,hCphase,htC⟩ :=
    NLARootRecursiveTimed.rootProgram_correct n bits (initial.indices 31) arena
      (normalizedCircle n 0 2 p) hBPmonic hBPdegree hBPunit
      (by simpa only [hB17] using hBfresh) {b with pc:=0} rfl hB0 hBBits hB15 hB17 hBwords
  have hCindex (i : ℕ) (hi : 40000 ≤ i) : c.indices i=b.indices i := by
    have h := hpost.index_frame i hi
    simpa only [NLARootRecursiveInitializedTop.cleared,
      Function.update_of_ne (by omega : i ≠ 5)] using h
  have cc : Cache n bits initial c := cb.transfer (by intro i hi lo h40 h41; exact hCindex i (by omega))
  obtain ⟨values,hRead,hError⟩ := hpost.root_words
  rw [hC19] at hRead
  have hReadC := (NLARootFiniteAssembly.reads_finRange_iff n arena c.memory values).mp hRead
  have hNorm := NLARootSeedActualRootBounds.coefficient_error_nodes_norm n bits hn hb
    (normalizedCircle n 0 2 p) hBPmonic hBPdegree hBPunit values hError
  let ready := scaleReady {c with pc:=0}
  obtain ⟨heReady,hhReady⟩ := scaleSetup_correct {c with pc:=0} rfl
  have cc0 : Cache n bits initial {c with pc:=0} := cc.transfer (by intros; rfl)
  have cReady : Cache n bits initial ready := scaleReady_cache cc0
  obtain ⟨hReady0,hReady15,hReady40,hReady41⟩ := scaleReady_pointers cc
  obtain ⟨d,heD,hhD,hpD,hD0,hD1,hD15,hDpower,hDwords,hmD,hiD,hrD⟩ :=
    NLAGeometricCoefficientScaleExecution.scaleProgram_correct n arena 2 1 {ready with pc:=0}
      rfl hReady0 (hReady15.trans hC19) (by simp [ready,scaleReady]) (by simp [ready,scaleReady])
  have cd : Cache n bits initial d := cReady.transfer (by intro i hi lo h40 h41; exact hiD i (by omega))
  have hD40 : d.indices 93040=arena := (hiD 93040 (by decide)).trans (hReady40.trans hC19)
  have hD41 : d.indices 93041=arena+2*n := (hiD 93041 (by decide)).trans (hReady41.trans hC20)
  let restored := run restoreAssignments {d with pc:=0}
  obtain ⟨heRestore,hhRestore,hpRestore⟩ := program_correct restoreAssignments {d with pc:=0} rfl
  have cr : Cache n bits initial {d with pc:=0} := cd.transfer (by intros; rfl)
  obtain ⟨hFinal0,hFinalBits,hFinalMeta⟩ := restored_metadata cr
  obtain ⟨hRestore0,hRestoreFront,hRestoreOut,hRestoreBits⟩ := restore_values {d with pc:=0} cd.zero
  have hOut : restored.indices 91051=arena := hRestoreOut.trans hD40
  have hFront : restored.indices 31=arena+2*n := hRestoreFront.trans hD41
  have hmRestore : restored.memory=d.memory := run_memory restoreAssignments {d with pc:=0}
  let ticks := 22+1+(tn+1+(tr+1+(6+1+((11*n+6)+1+(20+1+0)))))
  have hTrace : ChainExecution sources initial ticks restored :=
    ChainExecution.cons _ _ _ _ _ _ _ heA hhA
      (ChainExecution.cons _ _ _ _ _ _ _ heB hhB
      (ChainExecution.cons _ _ _ _ _ _ _ heC hhC
      (ChainExecution.cons _ _ _ _ _ _ _ heReady hhReady
      (ChainExecution.cons _ _ _ _ _ _ _ heD hhD
      (ChainExecution.cons _ _ _ _ _ _ _ heRestore hhRestore (ChainExecution.nil restored))))))
  let final : MachineState := {restored with pc:=size}
  have heAll : execute seedRootProgram ticks initial=some final := by
    exact NLARootSeedNormalizedRootCompile.chain_executes hTrace hpc
  refine ⟨ticks,final,heAll,seedRootProgram_halted final rfl,rfl,?_,?_⟩
  · refine ⟨hFinal0,hFinalBits,hFinalMeta,hOut,?_,?_,?_,?_,?_⟩
    · change restored.indices 31=restored.indices 91051+2*n
      rw [hFront,hOut]
    · refine ⟨values,?_,?_,?_⟩
      · intro j hj
        change readComplex restored.memory (restored.indices 91051) j=2*values ⟨j,hj⟩
        rw [hOut,hmRestore,hDwords j hj]
        have hBefore : readComplex ready.memory arena j=values ⟨j,hj⟩ := hReadC j hj
        rw [hBefore]
        norm_num
        ring
      · intro i
        rw [norm_mul]
        norm_num only [Complex.norm_ofNat]
        linarith [hNorm i]
      · rw [NLARootFactorErrorMerge.coefficientNorm_eq] at hError ⊢
        exact NLARootFactorErrorMerge.rescaled_child_error p values bits hError
    · intro x hx
      change restored.memory x=initial.memory x
      rw [hmRestore]
      have hxA : x < arena := lt_of_lt_of_le hx hOldArena
      exact (hmD x (Or.inl hxA)).trans ((hpost.memory_prefix x hxA).trans
        ((hmB x (Or.inl hx)).trans (congrFun hmA x)))
    · intro i hi hnot hout
      change restored.indices i=initial.indices i
      refine (restore_high_frame {d with pc:=0} i hi hnot).trans ((hiD i (by omega)).trans ?_)
      have hReadyIndex : ready.indices i=c.indices i :=
        (scaleReady_frames {c with pc:=0}).2.1 i (by omega) (by omega) (by omega) (by omega)
      exact hReadyIndex.trans ((hCindex i hi).trans ((hBindex i hi).trans
        (save_high_frame {initial with pc:=0} i hi hout)))
    · intro i hi
      change restored.registers i=initial.registers i
      refine (congrFun (run_reals restoreAssignments {d with pc:=0}) i).trans ((hrD i (by omega)).trans ?_)
      have hReadyReal : ready.registers i=c.registers i :=
        (scaleReady_frames {c with pc:=0}).2.2 i (by omega) (by omega)
      exact hReadyReal.trans ((hpost.real_frame i hi).trans ((hrB i hi).trans
        (congrFun (run_reals saveAssignments {initial with pc:=0}) i)))
  · have htBR : (tn:ℝ) ≤ (NLARootCirclePreparationExecution.preparationClock 2 n:ℝ)+17 := by
      exact_mod_cast htB
    dsimp [ticks]
    push_cast
    linarith [htC]

end NLARootSeedNormalizedRootExecution
end
