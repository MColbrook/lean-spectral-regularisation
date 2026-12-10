module

public import SpectralRegularisation.Implementation.RootAssemblyStoredChildABIWork
public import SpectralRegularisation.Implementation.RootAssemblyReusableRetainedBasisWork

@[expose] public section


noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000
namespace NLARootAssemblyStoredChild
open DeterministicSpectralRegularisation Matrix NLARootLiteralFirstSelection NLARootLocalStagePotential
  NLARootAssemblyFirstStop NLARootAssemblyRetainedInput NLARootAssemblyPhysicalChild NLARootAssemblyFirstNonterminal
  NLARootSeedPhysicalGramVector NLARootSeedGramMatrices NLARootSeedPhysicalGramTriangular
  NLARootSeedPhysicalGramProgram NLABalancedRecoveryStageSequence NLANaturalIndexCode
  NLARootAssemblyRetainedCollection NLARootAssemblyRetainedLabels NLARootAssemblySelectedSource
open NLAMatrixMemoryRefinement NLARootSeedTriangularRoot NLARootSeedTriangularProgram
open scoped Matrix.Norms.L2Operator BigOperators Classical

/-- The ordinary child-extraction code itself works on any current retained
reference. This specializes the physical ABI proof of child_on_stop_ready to
its actual inputs instead of the seed-history witness. -/
theorem child_from_current_reference {n : ℕ} {A : CMatrix n} {δ : ℝ} {s : MachineState}
    (dim:s.indices 0=n) (span:s.indices 120001+2*(n*n)≤s.indices 31) (hA : ‖A‖≤1) (hh : δ<1/2)
    (close:‖matrix n s 120001-A‖<δ/3)
    (inv:matrix n s 120002*matrix n s 120003=1 ∧ matrix n s 120003*matrix n s 120002=1)
    (diag:matrix n s 120001=matrix n s 120002*diagonal (nodes n s)*matrix n s 120003)
    (bad:0<s.indices 114013) (less:s.indices 114013<n)
    (count:(labels (values n (s.indices 114011) s) ((s.registers 114001)^2) n).length+s.indices 114013=n)
    (gap:Fin n→ℝ)
    (cap:∀ i:Fin n,scoreWord s i≤(s.registers 114001)^2 →
      ‖basisProjector (matrix n s 120002) (matrix n s 120003) i‖≤s.registers 114001*gap i) :
    let out:=destBase n (s.indices 120002) (s.indices 114011) (s.indices 31)+2*(n*n)
    ∃ (t : ℕ) (final : MachineState) (m : ℕ) (e : Fin m ↪ Fin n),
      execute core t {s with pc:=0}=some final ∧ Halted core final ∧ t≤2120*(n+1)^3 ∧
      final.indices 0=n ∧ final.indices 114013=s.indices 114013 ∧ final.registers 90000=s.registers 90000 ∧
      final.indices 91063=out+2*(n*n)+4*n ∧ final.indices 91064=out+4*(n*n)+4*n ∧
      final.indices 91065=out+8*(n*n)+4*n ∧ final.indices 31=out+10*(n*n)+4*n ∧
      n-m=s.indices 114013 ∧ 0<n-m ∧ n-m<n  ∧
      m+s.indices 114013=n ∧ StrictMono e ∧
      (∀ k : Fin n,(∃ i,e i=k) ↔ scoreWord s k≤(s.registers 114001)^2) ∧
      let B:=matrix n s 120001
      let X:=matrix n s 120002
      let W:=matrix n s 120003
      let S:=readMatrix final.memory (final.indices 91063) n
      let J:=readMatrix final.memory (final.indices 91064) n
      let T:=readMatrix final.memory (final.indices 91065) n
      let Y:=J*X
      let Z:=W*S
      let Hc:=T.submatrix (trailing n m) (trailing n m)
      T=J*B*S ∧ J*S=1 ∧ S*J=1 ∧ ‖S‖*‖J‖≤1.02 ∧ Y*Z=1 ∧ Z*Y=1 ∧
      T=Y*diagonal (nodes n s)*Z ∧ ‖Hc‖≤1.02*(1+δ/3) ∧ ‖(1/2:ℂ)•Hc‖≤1 ∧
      (∀ a b : Fin n,m ≤ a.val → b.val<m → T a b=0) ∧
      ∀ i : Fin m,let P:=basisProjector Y Z (e i)
        (∀ a : Fin n,m ≤ a.val → Y a (e i)=0) ∧ (∀ a b : Fin n,m ≤ a.val → P a b=0) ∧
          P*T=nodes n s (e i) • P ∧ ‖P‖≤1.02*s.registers 114001*gap (e i) := by
  intro out
  let s₀:={s with pc:=0}
  let x:=s.indices 120002
  let dest:=destBase n x (s.indices 114011) (s.indices 31)
  let sc:=values n (s.indices 114011) s
  let c:=(s.registers 114001)^2
  let m:=(labels sc c n).length
  let e:=embed sc c n
  have dimensionWord:=dim
  have transferred : matrixColumn n x s.memory=NLARootAssemblyRetainedInput.col (matrix n s 120002) := by
    funext j
    apply PiLp.ext;intro i
    exact (NLARootSeedDualRowsMeaning.readMatrix_entry n x s.memory i j).symm
  let eqv:=(WithLp.linearEquiv 2 ℂ (Fin n→ℂ)).symm
  have unit : IsUnit (matrix n s 120002) :=
    ⟨⟨_,matrix n s 120003,inv.1,inv.2⟩,rfl⟩
  have li : LinearIndependent ℂ (matrixColumn n x s.memory) := by
    rw [transferred]
    exact (Matrix.linearIndependent_cols_of_isUnit unit).map' eqv.toLinearMap (LinearMap.ker_eq_bot.mpr eqv.injective)
  have li₀ : LinearIndependent ℂ (matrixColumn (s₀.indices 0) (s₀.indices 120002) s₀.memory) := by
    change LinearIndependent ℂ (matrixColumn (s.indices 0) x s.memory)
    rwa [dimensionWord]
  obtain ⟨u,a,ex,ha,cu,ar⟩:=adapted s₀ rfl li₀
  change NLARootAssemblySelectedSource.Result (s.indices 0) x (destBase (s.indices 0) x (s.indices 114011) (s.indices 31)) (s.indices 114011) c s₀ a at ar
  rw [dimensionWord] at ar
  change u≤1110*(s.indices 0+1)^3 at cu
  rw [dimensionWord] at cu
  have cm : m+s.indices 114013=n := count
  have mn : m<n := by omega
  have selected := embedding_spec sc c n
  have cutoff (k : Fin n) : (∃ i,e i=k) ↔ scoreWord s k≤(s.registers 114001)^2 := by
    have good:=selected.2 k
    simpa [k.isLt,e,sc,c,scoreWord,values,NLAPolynomialDegree.readComplex] using good
  have trailingCount : n-m=s.indices 114013 := by omega
  let g:=run configure {a with pc:=0}
  have args:=program_correct configure {a with pc:=0} rfl
  obtain ⟨nn,dd,oo,bb,ff⟩:=config_values a
  have gm : g.memory=a.memory := run_memory configure {a with pc:=0}
  have gl : LinearIndependent ℂ (matrixColumn n dest g.memory) := by rw [gm];exact ar.independent
  have pr (i : Fin m) : matrixColumn n dest g.memory (Fin.castLE mn.le i)=NLARootAssemblyRetainedInput.col (matrix n s 120002) (e i) := by
    rw [gm,←transferred]
    exact ar.retained i (lt_of_lt_of_le i.isLt mn.le)
  have bp : g.indices 34=s.indices 120001 := bb.trans (execute_keeps_index adaptedProgram 120001 u s₀ a original_matrix_pointer ex)
  have bs : s.indices 120001+2*(n*n)≤dest := by
    have old:=span
    dsimp [dest,destBase];omega
  have indir : readMatrix g.memory (g.indices 34) n=matrix n s 120001 := by
    rw [gm,bp]
    exact NLARootSeedTriangularViews.readMatrix_prefix_eq n (s.indices 120001) dest a.memory s.memory bs ar.prefix_memory
  obtain ⟨w,z,ez,hz,_,cw,tr⟩:=triangularProgram_correct n dest out {g with pc:=0} rfl (nn.trans ar.nword)
    (dd.trans ar.destword) (oo.trans ar.outword) le_rfl (by change g.indices 34+2*(n*n)≤dest+2*(n*n);rw [bp];omega)
    (by change g.indices 31≤out;exact (ff.trans ar.outword).le) gl
  have theory:=retained_current_basis (source:=dest) (out:=out) mn hA close inv diag hh e g z tr.basis pr gap
    (fun i=>cap (e i) ((cutoff (e i)).mp ⟨i,rfl⟩))
  have eu : readMatrix z.memory (z.indices 91063) n=storedMatrix n out z.memory :=
    tr.unitary.trans (columns_eq_storedMatrix n out z.memory)
  have et : readMatrix z.memory (z.indices 91065) n=dual (outputColumn n out z.memory)*matrix n s 120001*storedMatrix n out z.memory := by
    rw [tr.triangular]
    change conjugated (readMatrix g.memory (g.indices 34) n) _=_
    rw [indir,conjugated,columns_eq_storedMatrix]
  have ew:=execute_sequence (NLANaturalIndexCode.program configure) triangularProgram {a with pc:=0} g z configure.length w args.1 args.2.1 ez
  have hw:=halted_sequence (NLANaturalIndexCode.program configure) triangularProgram z hz
  have all:=execute_sequence adaptedProgram after s₀ a _ u (configure.length+1+w) ex ha ew
  have endcore:=halted_sequence adaptedProgram after _ hw
  have call:=all
  have halt:=endcore
  have badKept : programKeepsIndex core 114013 := by unfold programKeepsIndex;decide
  have realKept : NLARealRegisterFrames.programRealWritesBelow core 89999 := by
    unfold NLARealRegisterFrames.programRealWritesBelow;decide
  have kb:=execute_keeps_index core 114013 _ _ _ badKept call
  have kr:=NLARealRegisterFrames.execute_keeps_large_reals core 89999 _ _ _ realKept call 90000 (by decide)
  refine ⟨_,_,m,e,call,halt,?_,tr.dimension,kb,kr,tr.unitary_pointer,tr.dual_pointer,tr.triangular_pointer,tr.live_frontier,
    trailingCount,by omega,by omega,cm,selected.1,cutoff,?_⟩
  · change u+1+(6+1+w)≤2120*(n+1)^3
    nlinarith only [cu,cw,Nat.zero_le (n^3),Nat.zero_le (n^2),Nat.zero_le n]
  · dsimp only [relocateState]
    rw [eu,tr.dual,et]
    exact ⟨rfl,theory⟩

end NLARootAssemblyStoredChild
end
