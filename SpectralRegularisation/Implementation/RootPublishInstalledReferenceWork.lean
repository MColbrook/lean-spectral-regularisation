module

public import SpectralRegularisation.Implementation.RootOutputFirstPublicLayoutWork
public import SpectralRegularisation.Implementation.RootInstalledArrayViewsWork

@[expose] public section

/-! The protected-input and register-publishing proof follows RootAssemblyFirstPublicPrefixWork.
The consumer can now be any halted fixed program, including a noninitial stopping test. -/
noncomputable section
set_option autoImplicit false
namespace NLARootInstalledPublication
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLALiteralMemoryShift NLAMatrixMemoryRefinement NLARootAssemblyFirstPublicLayout NLARootFinalStoredOutput
  NLARootIndividualReference
open scoped Matrix.Norms.L2Operator

def layout (n : ℕ) (s : MachineState) : Layout :=
  ⟨n,s.indices 15,s.indices 16,s.indices 17,s.indices 18,s.indices 31⟩

structure Ready (n : ℕ) (A : CMatrix n) (v w : MachineState) : Prop where
  dimension : w.indices 0=n
  live : Live (layout n w)
  input : readMatrix w.memory (w.indices 15) n=A
  x : readMatrix w.memory (w.indices 16) n=physicalX n v
  inv : readMatrix w.memory (w.indices 17) n=physicalW n v
  z : (fun i : Fin n=>NLAPolynomialDegree.readComplex w.memory (w.indices 18) i.val)=physicalValues n v
  bad : w.indices 28=v.indices 114013
  flag : w.indices 29=v.indices 120190

attribute [local irreducible] published NLANaturalIndexCode.run
theorem publish_run (code : Program) (n : ℕ) (A : CMatrix n) (δ : ℝ) (t : ℕ) (v : MachineState)
    (ev : execute code t (initialState n A δ)=some v) (hv : Halted code v) :
    ∃ (u : ℕ) (w : MachineState),execute (fixedProgram code) u (initialState n A δ)=some w ∧
      Halted (fixedProgram code) w ∧ u≤2*t+6*NLALiteralInputCopy.length n+38 ∧ Ready n A v w := by
  let initial := initialState n A δ
  let k := NLALiteralInputCopy.length n
  obtain ⟨tc,copied,ec,hc,ct,base,saved,idx,regs,mem,low⟩ := NLALiteralInputCopy.copied_input_with_clock n A δ
  have start : Sim k initial.memory initial {copied with pc:=0} := ⟨rfl,base,regs,idx,mem,low⟩
  obtain ⟨done,he,sim⟩ := simulate_execute code t initial {copied with pc:=0} v start ev
  have hh' := simulate_halted code v done sim hv
  have dim : done.indices 30=n := (execute_keeps_index _ 30 _ _ _ (saved_dimension code 0) he).trans saved
  have prep : execute (program publish) publish.length {done with pc:=0}=some (published done) ∧
      Halted (program publish) (published done) := by
    have p:=program_correct publish {done with pc:=0} rfl
    exact ⟨by simpa only [published] using p.1,by simpa only [published] using p.2.1⟩
  let total:=tc+1+(2*t+1+(publish.length+1+0))
  have trace : ChainExecution (NLARootAssemblyFirstPublicLayout.sources code) initial total (published done) :=
    .cons _ _ _ copied _ tc _ ec hc
      (.cons _ _ copied done _ _ _ he hh' (.cons _ [] done _ _ _ 0 prep.1 prep.2 (.nil _)))
  have exec:=NLARootChargedChainEndpoint.chain_executes (NLARootAssemblyFirstPublicLayout.sources code) (endPc code)
    (by simp [NLARootAssemblyFirstPublicLayout.sources]) initial _ total rfl trace
  let w:={published done with pc:=endPc code}
  have hw : execute (fixedProgram code) total initial=some w := exec
  have fields : w.indices 0=done.indices 30 ∧ w.indices 15=2 ∧
    w.indices 16=done.indices 0+done.indices (bank 120002) ∧
    w.indices 17=done.indices 0+done.indices (bank 120003) ∧
    w.indices 18=done.indices 0+done.indices (bank 120004) ∧
    w.indices 28=done.indices (bank 114013) ∧ w.indices 29=done.indices (bank 120190) ∧
    w.indices 31=w.indices 16+w.indices 17+w.indices 18+6*(w.indices 0*w.indices 0)+2*w.indices 0+2 ∧
    w.memory=done.memory := published_values done
  have halt := fixed_halted code w rfl
  clear_value w
  rcases fields with ⟨nOut,aOut,xOut,wOut,zOut,bad,flag,cap,mOut⟩
  rw [dim] at nOut
  rw [nOut] at cap
  rw [sim.base,sim.idx] at xOut wOut zOut
  rw [sim.idx] at bad flag
  have originalMatrix : readMatrix w.memory (w.indices 15) n=A := by
    rw [mOut,aOut,NLARootSeedTriangularViews.readMatrix_prefix_eq n 2 k done.memory initial.memory
      (by dsimp [k,NLALiteralInputCopy.length];omega) sim.memoryBelow]
    exact (NLARootSeedLiteralPrelude.literal_inputs n A δ).2.2.2
  obtain ⟨ba,bx,bw,bz,bf⟩:=NLARootInstalledArrayViews.frontier_bounds n (w.indices 16) (w.indices 17) (w.indices 18)
  rw [←cap] at ba bx bw bz bf
  refine ⟨total,w,hw,halt,?_,nOut,
    ⟨by simpa only [layout,Layout.square,aOut] using ba,bx,bw,bz,bf⟩,originalMatrix,?_,?_,?_,bad,flag⟩
  · have length : publish.length=18:=rfl
    dsimp only [total];rw [length];omega
  · rw [mOut,xOut]
    exact (NLARootInstalledArrayViews.shift_readMatrix done v k n _ sim.memory).trans (NLARootInstalledArrayViews.matrix_words v _ _)
  · rw [mOut,wOut]
    exact (NLARootInstalledArrayViews.shift_readMatrix done v k n _ sim.memory).trans (NLARootInstalledArrayViews.matrix_words v _ _)
  · rw [mOut,zOut]
    exact (NLARootInstalledArrayViews.shift_queries done v k _ n sim.memory).trans (NLARootInstalledArrayViews.node_words v n)

end NLARootInstalledPublication
end
