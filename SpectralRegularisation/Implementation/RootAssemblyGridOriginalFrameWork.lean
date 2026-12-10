module


public import SpectralRegularisation.Implementation.RootAssemblyStoppedDimensionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000
namespace NLARootAssemblyGridOrigin
open DeterministicSpectralRegularisation Matrix NLARootLiteralFirstSelection NLARootLocalStagePotential
  NLARootAssemblyFirstStop NLARootAssemblyRetainedInput NLARootAssemblyPhysicalChild NLARootAssemblyFirstNonterminal
  NLARootSeedPhysicalGramVector NLARootSeedGramMatrices NLARootSeedPhysicalGramTriangular
  NLARootSeedPhysicalGramProgram NLABalancedRecoveryStageSequence NLANaturalIndexCode
  NLARootAssemblyRetainedCollection NLARootAssemblyRetainedLabels NLARootAssemblySelectedSource
open NLAMatrixMemoryRefinement NLARootSeedTriangularRoot NLARootSeedTriangularProgram
open NLARootAssemblyStoredChild NLARootAssemblyChildReceiver
open scoped Matrix.Norms.L2Operator BigOperators Classical

def protectedEnd (n : ℕ) (s : MachineState) := destBase n (s.indices 120002) (s.indices 114011) (s.indices 31)

/-- Exposes the prefix invariant of the executed Gram and triangular
kernels used in `child_on_stop_ready`. The two allocations begin past the
old spectrum and the selector's squared-score array. -/
theorem dispatch_prefix {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program} {p : Parameters} {s : MachineState}
    (res : NLARootLiteralFirstSelection.Result n A δ seed p s)
    (flag : s.indices 120190=0) (bad : 0<s.indices 114013) {ticks : ℕ} {final : MachineState}
    (exec : execute dispatched ticks {s with pc:=0}=some final) (halt : Halted dispatched final) :
    protectedEnd n s≤final.indices 31 ∧ ∀ j,j<protectedEnd n s → final.memory j=s.memory j := by
  let s₀:={s with pc:=0}
  let x:=s.indices 120002
  let dest:=destBase n x (s.indices 114011) (s.indices 31)
  let sc:=values n (s.indices 114011) s
  let c:=(s.registers 114001)^2
  let out:=dest+2*(n*n)
  have dimensionWord:=res.reference.dimension
  have transferred : matrixColumn n x s.memory=NLARootAssemblyRetainedInput.col (matrix n s 120002) := by
    funext j
    apply PiLp.ext;intro i
    exact (NLARootSeedDualRowsMeaning.readMatrix_entry n x s.memory i j).symm
  let eqv:=(WithLp.linearEquiv 2 ℂ (Fin n→ℂ)).symm
  have unit : IsUnit (matrix n s 120002) :=
    ⟨⟨_,matrix n s 120003,res.reference.inverse.1,res.reference.inverse.2⟩,rfl⟩
  have li : LinearIndependent ℂ (matrixColumn n x s.memory) := by
    rw [transferred]
    exact (Matrix.linearIndependent_cols_of_isUnit unit).map' eqv.toLinearMap (LinearMap.ker_eq_bot.mpr eqv.injective)
  have li₀ : LinearIndependent ℂ (matrixColumn (s₀.indices 0) (s₀.indices 120002) s₀.memory) := by
    change LinearIndependent ℂ (matrixColumn (s.indices 0) x s.memory)
    rwa [dimensionWord]
  obtain ⟨u,a,ex,ha,cu,ar⟩:=adapted s₀ rfl li₀
  change NLARootAssemblySelectedSource.Result (s.indices 0) x (destBase (s.indices 0) x (s.indices 114011) (s.indices 31)) (s.indices 114011) c s₀ a at ar
  rw [dimensionWord] at ar
  have doChild : NLARootAssemblyRecursionFork.takesChild s := (NLARootAssemblyRecursionFork.meaning res).mpr ⟨flag,bad⟩
  let g:=run configure {a with pc:=0}
  have args:=program_correct configure {a with pc:=0} rfl
  obtain ⟨nn,dd,oo,bb,ff⟩:=config_values a
  have gm : g.memory=a.memory := run_memory configure {a with pc:=0}
  have gl : LinearIndependent ℂ (matrixColumn n dest g.memory) := by rw [gm];exact ar.independent
  have bp : g.indices 34=s.indices 120001 := bb.trans (execute_keeps_index adaptedProgram 120001 u s₀ a original_matrix_pointer ex)
  have bs : s.indices 120001+2*(n*n)≤dest := by
    have old:=res.reference.b_span
    dsimp [dest,destBase];omega
  obtain ⟨w,z,ez,hz,_,cw,tr⟩:=triangularProgram_correct n dest out {g with pc:=0} rfl (nn.trans ar.nword)
    (dd.trans ar.destword) (oo.trans ar.outword) le_rfl (by change g.indices 34+2*(n*n)≤dest+2*(n*n);rw [bp];omega)
    (by change g.indices 31≤out;exact (ff.trans ar.outword).le) gl
  have ew:=execute_sequence (NLANaturalIndexCode.program configure) triangularProgram {a with pc:=0} g z configure.length w args.1 args.2.1 ez
  have hw:=halted_sequence (NLANaturalIndexCode.program configure) triangularProgram z hz
  have all:=execute_sequence adaptedProgram after s₀ a _ u (configure.length+1+w) ex ha ew
  have endcore:=halted_sequence adaptedProgram after _ hw
  obtain ⟨call,doneCall⟩:=NLARootAssemblyRecursionFork.enter core s _ doChild _ all endcore
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ call exec doneCall halt).2
  rw [←eq]
  constructor
  · change dest≤z.indices 31
    rw [tr.live_frontier];dsimp [out];omega
  · intro j hj
    change z.memory j=s.memory j
    have low : j<dest:=hj
    exact (tr.frame.memory j (Or.inl (by change j<dest+2*(n*n);omega))).trans
      ((congrFun gm j).trans (ar.prefix_memory j low))

end NLARootAssemblyGridOrigin
end
