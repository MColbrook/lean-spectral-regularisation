module

public import SpectralRegularisation.Implementation.RootSeedTargetProductProgramWork

@[expose] public section

/-! Actual target-polynomial construction from ordinary node memory. Every
stage execution is supplied internally. The tree's padded root is monic of
the actual node count, all needed coefficients are present, and the precise
tree frontier is computed by four charged natural instructions. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTargetProductExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLANaturalIndexCode NLAUniformMatrixScheduler NLARootSeedNormalizedRootCache
  NLARootSeedTargetProductProgram NLAPolynomialProductTreeLayout

structure Result (initial final : MachineState) : Prop where
  dimension : final.indices 0=initial.indices 0
  precision : final.indices 4500=initial.indices 4500
  metadata : ∀ i,15 ≤ i → i ≤ 30 → final.indices i=initial.indices i
  nodes_pointer : final.indices 91051=initial.indices 91051
  target_pointer : final.indices 91050=levelBase (initial.indices 31) 138
    (Nat.clog 2 (initial.indices 0)) (Nat.clog 2 (initial.indices 0))
  frontier : final.indices 31=levelBase (initial.indices 31) 138
    (Nat.clog 2 (initial.indices 0)) (Nat.clog 2 (initial.indices 0)+1)
  monic : (targetPolynomial initial).Monic
  degree : (targetPolynomial initial).natDegree=initial.indices 0
  coefficients : ∀ j,j ≤ initial.indices 0 →
    readComplex final.memory (final.indices 91050) j=(targetPolynomial initial).coeff j
  original_nodes : ∀ j < initial.indices 0,
    readComplex final.memory (initial.indices 91051) j=
      readComplex initial.memory (initial.indices 91051) j
  memory_frame : ∀ x,x < initial.indices 31 ∨ final.indices 31 ≤ x →
    final.memory x=initial.memory x
  index_frame : ∀ i,40000 ≤ i → i ≠ 91050 → (i < 93000 ∨ 93100 ≤ i) →
    final.indices i=initial.indices i
  real_frame : ∀ i,32 ≤ i → final.registers i=initial.registers i

theorem targetProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hBefore : initial.indices 91051+2*initial.indices 0 ≤ initial.indices 31) :
    ∃ ticks final,execute targetProgram ticks initial=some final ∧ Halted targetProgram final ∧
      final.pc=NLARootSeedTargetProductProgram.size ∧
      ticks ≤ NLAPolynomialProductTreeRootExecution.treeClock 2 (initial.indices 0)+56 ∧
      Result initial final := by
  let n := initial.indices 0
  let bits := initial.indices 4500
  let K := Nat.clog 2 n
  let points := fun j=>readComplex initial.memory (initial.indices 91051) j
  have hInit : {initial with pc:=0}=initial := by rw [←hp]
  let a := run NLARootSeedNormalizedRootProgram.saveAssignments {initial with pc:=0}
  obtain ⟨heA,hhA,hpA⟩ := program_correct NLARootSeedNormalizedRootProgram.saveAssignments {initial with pc:=0} rfl
  have haEq : a=run NLARootSeedNormalizedRootProgram.saveAssignments initial := by dsimp [a]; rw [hInit]
  have ca : Cache n bits initial a := by rw [haEq]; exact save_cache n bits initial rfl rfl
  have hmA : a.memory=initial.memory := run_memory _ {initial with pc:=0}
  obtain ⟨hA0,hA15,hA17,hA93000,hA93031,hA93045,hA93090⟩ :=
    NLARootSeedNormalizedRootProgram.save_values {initial with pc:=0}
  have hANodes : a.indices 91051=initial.indices 91051 :=
    NLARootSeedNormalizedRootProgram.save_high_frame {initial with pc:=0} 91051 (by decide) (Or.inl (by decide))
  let b := run nodeAssignments {a with pc:=0}
  obtain ⟨heB,hhB,hpB⟩ := program_correct nodeAssignments {a with pc:=0} rfl
  obtain ⟨hB15,hB42,hB0,hB17⟩ := node_values {a with pc:=0} ca.zero
  have cb : Cache n bits initial b := node_cache (ca.transfer (by intros; rfl))
  have hmB : b.memory=initial.memory := (run_memory nodeAssignments {a with pc:=0}).trans hmA
  obtain ⟨tt,c,heC,hhC,hpC,htC,hSize,hUpper,hL,hDepth,hNodes,hCapacity,hRoot,hMonic,hDegree,
    hCoeffs,hRows,hPoints,hmC,hiC,hrC⟩ :=
    NLAPolynomialProductTree.treeProgram_correct 2 n (initial.indices 91051) (initial.indices 31)
      (by decide) points hBefore {b with pc:=0} rfl
      (hB0.trans hA0) (hB15.trans hANodes) (hB17.trans hA17)
      (by intro j hj; change readComplex b.memory _ j=points j; rw [hmB])
  have cc : Cache n bits initial c := cb.transfer (by intro i hi lo h40 h41; exact hiC i (by omega))
  have hC42 : c.indices 93042=initial.indices 91051 :=
    (hiC 93042 (by decide)).trans (hB42.trans hANodes)
  change c.indices 2206=levelBase (initial.indices 31) 138 K K at hRoot
  change c.indices 2205=2^K+1 at hCapacity
  have hSizePow : n ≤ 2^K := by simpa only [hL] using hSize
  have hEnd : c.indices 2206+138*c.indices 2205=
      levelBase (initial.indices 31) 138 K (K+1) := by
    rw [hRoot,hCapacity,levelBase_succ,nodeCount_last,Nat.one_mul,coefficientCapacity]
  let d := run outputAssignments {c with pc:=0}
  obtain ⟨heD,hhD,hpD⟩ := program_correct outputAssignments {c with pc:=0} rfl
  obtain ⟨hD40,hD41⟩ := output_values {c with pc:=0} cc.zero
  have cd : Cache n bits initial d := output_cache (cc.transfer (by intros; rfl))
  have hD42 : d.indices 93042=initial.indices 91051 :=
    (output_frame {c with pc:=0} 93042 (by decide) (by decide)).trans hC42
  let e := run NLARootSeedNormalizedRootProgram.restoreAssignments {d with pc:=0}
  obtain ⟨heE,hhE,hpE⟩ := program_correct NLARootSeedNormalizedRootProgram.restoreAssignments {d with pc:=0} rfl
  have cd0 : Cache n bits initial {d with pc:=0} := cd.transfer (by intros; rfl)
  obtain ⟨hE0,hEBits,hEMetadata⟩ := restored_metadata cd0
  obtain ⟨hRestore0,hRestoreFront,hRestoreNodes,hRestoreBits⟩ :=
    NLARootSeedNormalizedRootProgram.restore_values {d with pc:=0} cd.zero
  have ce : Cache n bits initial e := cd.transfer (by
    intro i hi lo h40 h41
    exact NLARootSeedNormalizedRootProgram.restore_high_frame {d with pc:=0} i (by omega) (by omega))
  have hE42 : e.indices 93042=initial.indices 91051 :=
    (NLARootSeedNormalizedRootProgram.restore_high_frame {d with pc:=0} 93042 (by decide) (by decide)).trans hD42
  let f := run pointerAssignments {e with pc:=0}
  obtain ⟨heF,hhF,hpF⟩ := program_correct pointerAssignments {e with pc:=0} rfl
  obtain ⟨hF50,hF51,hF0,hF31⟩ := pointer_values {e with pc:=0} ce.zero
  have hTarget : f.indices 91050=levelBase (initial.indices 31) 138 K K :=
    hF50.trans (hRestoreNodes.trans (hD40.trans hRoot))
  have hNodePointer : f.indices 91051=initial.indices 91051 := hF51.trans hE42
  have hFront : f.indices 31=levelBase (initial.indices 31) 138 K (K+1) :=
    hF31.trans (hRestoreFront.trans (hD41.trans hEnd))
  have hmFinal : f.memory=c.memory := (run_memory pointerAssignments {e with pc:=0}).trans
    ((run_memory NLARootSeedNormalizedRootProgram.restoreAssignments {d with pc:=0}).trans
      (run_memory outputAssignments {c with pc:=0}))
  let ticks := 22+1+(2+1+(tt+1+(4+1+(20+1+(2+1+0)))))
  have hTrace : ChainExecution sources initial ticks f :=
    ChainExecution.cons _ _ _ _ _ _ _ heA hhA
      (ChainExecution.cons _ _ _ _ _ _ _ heB hhB
      (ChainExecution.cons _ _ _ _ _ _ _ heC hhC
      (ChainExecution.cons _ _ _ _ _ _ _ heD hhD
      (ChainExecution.cons _ _ _ _ _ _ _ heE hhE
      (ChainExecution.cons _ _ _ _ _ _ _ heF hhF (ChainExecution.nil f))))))
  let final : MachineState := {f with pc:=NLARootSeedTargetProductProgram.size}
  refine ⟨ticks,final,chain_executes hTrace hp,target_halted final rfl,rfl,?_,?_⟩
  · have hticks : ticks=tt+56 := by dsimp only [ticks]; omega
    rw [hticks]
    exact Nat.add_le_add_right htC 56
  constructor
  · exact hF0.trans hE0
  · exact (pointer_frame {e with pc:=0} 4500 (by decide) (by decide)).trans hEBits
  · intro i hi hj
    exact (pointer_frame {e with pc:=0} i (by omega) (by omega)).trans (hEMetadata i hi hj)
  · exact hNodePointer
  · exact hTarget
  · exact hFront
  · exact hMonic
  · exact hDegree
  · intro j hj
    change readComplex f.memory (f.indices 91050) j=(targetPolynomial initial).coeff j
    rw [hmFinal,hTarget,←hRoot]
    exact hCoeffs j (by rw [hCapacity]; change j≤n at hj; omega)
  · intro j hj
    change readComplex f.memory _ j=_
    rw [hmFinal]
    exact hPoints j hj
  · intro x hx
    change x < initial.indices 31 ∨ f.indices 31 ≤ x at hx
    rw [hFront] at hx
    exact (congrFun hmFinal x).trans ((hmC x hx).trans (congrFun hmB x))
  · intro i hi hnot hout
    by_cases hNode : i=91051
    · subst i
      exact hNodePointer
    · refine (pointer_frame {e with pc:=0} i hnot hNode).trans
        ((NLARootSeedNormalizedRootProgram.restore_high_frame {d with pc:=0} i hi hNode).trans
        ((output_frame {c with pc:=0} i (by omega) (by omega)).trans
        ((hiC i (by omega)).trans ((node_frame {a with pc:=0} i (by omega) (by omega)).trans
        (NLARootSeedNormalizedRootProgram.save_high_frame {initial with pc:=0} i hi hout)))))
  · intro i hi
    exact (congrFun (run_reals pointerAssignments {e with pc:=0}) i).trans
      ((congrFun (run_reals NLARootSeedNormalizedRootProgram.restoreAssignments {d with pc:=0}) i).trans
      ((congrFun (run_reals outputAssignments {c with pc:=0}) i).trans
      ((hrC i hi).trans ((congrFun (run_reals nodeAssignments {a with pc:=0}) i).trans
      (congrFun (run_reals NLARootSeedNormalizedRootProgram.saveAssignments {initial with pc:=0}) i)))))

end NLARootSeedTargetProductExecution
end
