module

public import SpectralRegularisation.Implementation.RootAssemblyFirstPublicLayoutWork
public import SpectralRegularisation.LiteralInputCopyClock

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace NLARootAssemblyFirstPublicPrefix

open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLALiteralMemoryShift NLAMatrixMemoryRefinement NLARootLiteralFirstSelection
  NLARootAssemblyFirstPublicLayout NLARootFinalStoredOutput
open scoped Matrix.Norms.L2Operator

def layout (n : ℕ) (w : MachineState) : Layout :=
  ⟨n,w.indices 15,w.indices 16,w.indices 17,w.indices 18,w.indices 31⟩

/-- State at the actual handoff to the suffix. Its two saved branch registers,
the three source arrays and the original input are each tied to the literal
first-decision simulation used by the same execution. -/
structure Ready (n : ℕ) (A : CMatrix n) (δ : ℝ) (seed : Program)
    (p : NLARootLocalStagePotential.Parameters) (v w : MachineState) : Prop where
  selected : Result n A δ seed p v
  dimension : w.indices 0=n
  live : Live (layout n w)
  input : readMatrix w.memory (w.indices 15) n=A
  x : readMatrix w.memory (w.indices 16) n=matrix n v 120002
  inv : readMatrix w.memory (w.indices 17) n=matrix n v 120003
  z : (fun i : Fin n=>NLAPolynomialDegree.readComplex w.memory (w.indices 18) i.val)=nodes n v
  bad : w.indices 28=v.indices 114013
  flag : w.indices 29=v.indices 120190

attribute [local irreducible] published NLANaturalIndexCode.run

theorem actual_prefix :
    ∃ (seed code : Program) (K : ℝ), 0 < K ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ A : CMatrix n, ‖A‖ ≤ 1 → ∀ δ : ℝ, 0 < δ → δ < 1/2 →
        ∃ (u t : ℕ) (w v : MachineState) (p : NLARootLocalStagePotential.Parameters),
          execute (fixedProgram code) u (initialState n A δ)=some w ∧ Halted (fixedProgram code) w ∧
          (u:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12 ∧
          execute code t (initialState n A δ)=some v ∧ Halted code v ∧ Ready n A δ seed p v w := by
  obtain ⟨seed,code,K,_,hK,sel⟩ := exists_verified_literal_first_selection
  refine ⟨seed,code,2*K+100,by positivity,?_⟩
  intro n hn A hA δ hd hh
  let initial := initialState n A δ
  let k := NLALiteralInputCopy.length n
  obtain ⟨tc,copied,ec,hc,ct,base,saved,idx,regs,mem,low⟩ := NLALiteralInputCopy.copied_input_with_clock n A δ
  obtain ⟨t,_,v,p,ev,hv,res,_,_,clock⟩ := sel n A δ hn hd hh hA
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
  obtain ⟨ba,bx,bw,bz,bf⟩:=NLALiteralCandidateAssemblyInput.frontier_bounds n (w.indices 16) (w.indices 17) (w.indices 18)
  rw [←cap] at ba bx bw bz bf
  refine ⟨total,t,w,v,p,hw,halt,prefix_clock hn hd hh ct clock,ev,hv,res,nOut,
    ⟨by simpa only [layout,Layout.square,aOut] using ba,bx,bw,bz,bf⟩,originalMatrix,?_,?_,?_,bad,flag⟩
  · rw [mOut,xOut]
    exact NLALiteralCandidateAssemblyInput.shift_readMatrix done v k n _ sim.memory
  · rw [mOut,wOut]
    exact NLALiteralCandidateAssemblyInput.shift_readMatrix done v k n _ sim.memory
  · rw [mOut,zOut]
    exact NLALiteralCandidateAssemblyInput.shift_queries done v k _ n sim.memory

end NLARootAssemblyFirstPublicPrefix
end
