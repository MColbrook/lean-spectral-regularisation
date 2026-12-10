module


public import SpectralRegularisation.Implementation.RootAssemblySelectedSourceWork
public import SpectralRegularisation.Implementation.RootAssemblySelectorCountWork
public import SpectralRegularisation.Implementation.RootAssemblyFirstNonterminalWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblySelectedChild
open DeterministicSpectralRegularisation Matrix NLARootLiteralFirstSelection NLARootLocalStagePotential
  NLARootAssemblyFirstStop NLARootAssemblyRetainedInput NLARootAssemblyPhysicalChild NLARootAssemblyFirstNonterminal
  NLARootSeedPhysicalGramVector NLARootSeedGramMatrices NLARootSeedPhysicalGramTriangular
  NLARootSeedPhysicalGramProgram NLABalancedRecoveryStageSequence NLANaturalIndexCode
  NLARootAssemblyRetainedCollection NLARootAssemblyRetainedLabels NLARootAssemblySelectedSource
open scoped Matrix.Norms.L2Operator BigOperators Classical

def after : Program := sequenceProgram (NLANaturalIndexCode.program NLARootAssemblySelectedSource.arguments) gramProgram
def childProgram : Program := sequenceProgram adaptedProgram after

/-- A single actual execution starts at the first selector state, gathers exactly the accepted
eigenvectors, completes their basis with coordinates, and returns its conditioned adapted
matrix and inverse formula. Both the admitted labels and the proper child dimension are
derived from the selector words. -/
theorem child {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program} {p : Parameters} {s : MachineState}
    (res : NLARootLiteralFirstSelection.Result n A δ seed p s) (hn : 2≤n) (hA : ‖A‖≤1)
    (hd : 0<δ) (hh : δ<1/2) (bad : 0<s.indices 114013) :
    let out:=destBase n (s.indices 120002) (s.indices 114011) (s.indices 31)+2*(n*n)
    ∃ (t : ℕ) (final : MachineState) (m : ℕ) (e : Fin m ↪ Fin n),
      execute childProgram t {s with pc:=0}=some final ∧ Halted childProgram final ∧ t≤1720*(n+1)^3 ∧
      m+s.indices 114013=n ∧ StrictMono e ∧
      (∀ k : Fin n,(∃ i,e i=k) ↔ scoreWord s k≤(s.registers 114001)^2) ∧
      let B:=matrix n s 120001
      let X:=matrix n s 120002
      let W:=matrix n s 120003
      let S:=storedMatrix n out final.memory
      let J:=dual (outputColumn n out final.memory)
      let T:=J*B*S
      let Y:=J*X
      let Z:=W*S
      let Hc:=T.submatrix (trailing n m) (trailing n m)
      J*S=1 ∧ S*J=1 ∧ ‖S‖*‖J‖≤1.02 ∧ Y*Z=1 ∧ Z*Y=1 ∧
      T=Y*diagonal (nodes n s)*Z ∧ ‖Hc‖≤1.02*(1+δ/3) ∧ ‖(1/2:ℂ)•Hc‖≤1 ∧
      (∀ a b : Fin n,m ≤ a.val → b.val<m → T a b=0) ∧
      ∀ i : Fin m,let P:=basisProjector Y Z (e i)
        (∀ a : Fin n,m ≤ a.val → Y a (e i)=0) ∧ (∀ a b : Fin n,m ≤ a.val → P a b=0) ∧
          P*T=nodes n s (e i) • P ∧ ‖P‖≤1.02*s.registers 114001*Real.sqrt (gapWord s (e i)) := by
  intro out
  let s₀:={s with pc:=0}
  let x:=s.indices 120002
  let dest:=destBase n x (s.indices 114011) (s.indices 31)
  let sc:=values n (s.indices 114011) s
  let c:=(s.registers 114001)^2
  let m:=(labels sc c n).length
  let e:=embed sc c n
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
  change u≤1110*(s.indices 0+1)^3 at cu
  rw [dimensionWord] at cu
  have cm : m+s.indices 114013=n := NLARootAssemblySelectorCount.count res
  have mn : m<n := by omega
  have selected := embedding_spec sc c n
  have cutoff (k : Fin n) : (∃ i,e i=k) ↔ scoreWord s k≤(s.registers 114001)^2 := by
    have good:=selected.2 k
    simpa [k.isLt,e,sc,c,scoreWord,values,NLAPolynomialDegree.readComplex] using good
  let g:=load {a with pc:=0}
  have args:=program_correct arguments {a with pc:=0} rfl
  obtain ⟨nn,dd,oo,_⟩:=load_data {a with pc:=0}
  have gm : g.memory=a.memory := run_memory arguments {a with pc:=0}
  have gl : LinearIndependent ℂ (matrixColumn n dest g.memory) := by rw [gm];exact ar.independent
  have pr (i : Fin m) : matrixColumn n dest g.memory (Fin.castLE mn.le i)=NLARootAssemblyRetainedInput.col (matrix n s 120002) (e i) := by
    rw [gm,←transferred]
    exact ar.retained i (lt_of_lt_of_le i.isLt mn.le)
  obtain ⟨w,z,ez,hz,cw,bounds⟩:=retained_after_gram (source:=dest) (out:=out) mn res hn hA hd hh e
    {g with pc:=0} rfl (nn.trans ar.nword) (dd.trans ar.destword) (oo.trans ar.outword) le_rfl gl pr
    (fun i=>(cutoff (e i)).mp ⟨i,rfl⟩)
  have ew:=execute_sequence (NLANaturalIndexCode.program NLARootAssemblySelectedSource.arguments) gramProgram {a with pc:=0} g z arguments.length w args.1 args.2.1 ez
  have hw:=halted_sequence (NLANaturalIndexCode.program NLARootAssemblySelectedSource.arguments) gramProgram z hz
  have all:=execute_sequence adaptedProgram after s₀ a _ u (arguments.length+1+w) ex ha ew
  refine ⟨_,_,m,e,all,halted_sequence _ _ _ hw,?_,cm,selected.1,cutoff,bounds⟩
  change u+1+(5+1+w)≤1720*(n+1)^3
  nlinarith only [cu,cw,Nat.zero_le (n^3),Nat.zero_le (n^2),Nat.zero_le n]

end NLARootAssemblySelectedChild
end
