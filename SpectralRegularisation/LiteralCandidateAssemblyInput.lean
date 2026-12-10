module

public import SpectralRegularisation.LiteralInputCopy
public import SpectralRegularisation.LiteralMemoryShift
public import SpectralRegularisation.LiteralCandidateComputedInverse
public import SpectralRegularisation.Implementation.RootSeedTriangularViewsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NLALiteralCandidateAssemblyInput

open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
  NLALiteralMemoryShift NLAMatrixMemoryRefinement
open scoped Matrix.Norms.L2Operator

/-- Standard suffix ABI. All source spans and the full public output are
below the returned frontier. Positions 16--18 hold translated array addresses. -/
def publish : List Assignment := [
  .literal 21 0,.literal 22 2,.literal 23 6,
  .add 16 0 (bank 1301),.add 17 0 (bank 1302),.add 18 0 (bank 115022),
  .add 0 30 21,.literal 15 2,.mul 24 0 0,.mul 25 24 23,.mul 26 0 22,
  .add 31 16 17,.add 31 31 18,.add 31 31 25,.add 31 31 26,.add 31 31 22]

def publishDelta : Program := [.indexLiteral 27 1 1,.read 89 27 2,.halt]

def published (t : MachineState) : MachineState := run publish {t with pc:=0}
def counted (t : MachineState) : MachineState :=
  {t with pc:=2,indices:=Function.update t.indices 27 1,registers:=Function.update t.registers 89 (t.memory 1)}

theorem delta_execute (t : MachineState) :
    execute publishDelta 2 {t with pc:=0}=some (counted t) ∧ Halted publishDelta (counted t) := by
  simp [publishDelta,counted,execute,step,Halted]

def sources (candidate : Program) : List Program :=
  [NLALiteralInputCopy.copyInputProgram,instructions 0 candidate,program publish,publishDelta]
def endPc (candidate : Program) : ℕ := ((sources candidate).map List.length).sum
def fixedProgram (candidate : Program) : Program := chainCode (sources candidate) 0 (endPc candidate)++[.halt]

theorem fixed_halted (c : Program) (s : MachineState) (hp : s.pc=endPc c) : Halted (fixedProgram c) s := by
  have h:=instruction_at_prefix (chainCode (sources c) 0 (endPc c)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,fixedProgram,hp,endPc] using h

theorem published_values (t : MachineState) :
    let s:=counted (published t)
    s.indices 0=t.indices 30 ∧ s.indices 15=2 ∧ s.indices 16=t.indices 0+t.indices (bank 1301) ∧
    s.indices 17=t.indices 0+t.indices (bank 1302) ∧ s.indices 18=t.indices 0+t.indices (bank 115022) ∧
    s.indices 31=s.indices 16+s.indices 17+s.indices 18+6*(s.indices 0*s.indices 0)+2*s.indices 0+2 ∧
    s.memory=t.memory ∧ s.registers 89=t.memory 1 := by
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have mem : (published t).memory=t.memory := run_memory _ _
  simp [counted,published,publish,run,applyAssignment,destination,value,Function.update,bank,Nat.mul_comm]

theorem shift_readMatrix (t v : MachineState) (k n a : ℕ)
    (h : ∀ i,t.memory (k+i)=v.memory i) :
    readMatrix t.memory (k+a) n=readMatrix v.memory a n := by
  ext i j
  rw [NLARootSeedDualRowsMeaning.readMatrix_entry,NLARootSeedDualRowsMeaning.readMatrix_entry]
  apply Complex.ext <;> simp [NLAPolynomialDegree.readComplex,Nat.add_assoc,h]

theorem shift_queries (t v : MachineState) (k a n : ℕ)
    (h : ∀ i,t.memory (k+i)=v.memory i) :
    (fun i : Fin n=>NLAPolynomialDegree.readComplex t.memory (k+a) i.val)=
    (fun i : Fin n=>NLAPolynomialDegree.readComplex v.memory a i.val) := by
  funext i
  apply Complex.ext <;> simp [NLAPolynomialDegree.readComplex,Nat.add_assoc,h]

theorem frontier_bounds (n x w z : ℕ) :
    let F:=x+w+z+6*(n*n)+2*n+2
    2+2*n*n≤F ∧ x+2*n*n≤F ∧ w+2*n*n≤F ∧ z+2*n≤F ∧ 6*n*n+2*n≤F := by
  dsimp only
  simp only [Nat.mul_assoc]
  omega

attribute [local irreducible] published counted NLANaturalIndexCode.run

set_option maxHeartbeats 400000 in
/-- All runtime sources required by the final matrix arithmetic, attained
from literal input with a single deterministic program. -/
theorem exists_assembly_inputs :
    ∃ code : Program, ∀ (n : ℕ) (A : CMatrix n) (delta : ℝ),
      2 ≤ n → 0 < delta → delta < 1/2 → ‖A‖ ≤ 1 →
      ∃ ticks out, execute code ticks (initialState n A delta)=some out ∧ Halted code out ∧
        out.indices 0=n ∧ out.indices 15=2 ∧ out.registers 89=delta ∧
        out.indices 15+2*n*n≤out.indices 31 ∧ out.indices 16+2*n*n≤out.indices 31 ∧
        out.indices 17+2*n*n≤out.indices 31 ∧ out.indices 18+2*n≤out.indices 31 ∧
        6*n*n+2*n≤out.indices 31 ∧ readMatrix out.memory (out.indices 15) n=A ∧
        let X:=readMatrix out.memory (out.indices 16) n
        let W:=readMatrix out.memory (out.indices 17) n
        let z:=fun i : Fin n=>NLAPolynomialDegree.readComplex out.memory (out.indices 18) i.val
        ∃ E : CMatrix n, ‖E‖ < delta/2 ∧ Function.Injective z ∧
          X*W=1 ∧ W*X=1 ∧ A+E=X*Matrix.diagonal z*W ∧ 0<spectralGap (A+E) := by
  obtain ⟨candidate,allInputs⟩:=NLALiteralCandidateComputedInverse.exists_computed_inverse_diagonalisation
  refine ⟨fixedProgram candidate,?_⟩
  intro n A delta hn hd hHalf hA
  let initial:=initialState n A delta
  let k:=NLALiteralInputCopy.length n
  obtain ⟨tc,copied,ec,hc,base,saved,idx,regs,mem,low⟩:=NLALiteralInputCopy.copied_input n A delta
  obtain ⟨t,v,ev,hv,E,small,inj,hXW,hWX,diag,gap⟩:=allInputs n A delta hn hd hHalf hA
  have start : Sim k initial.memory initial {copied with pc:=0} := ⟨rfl,base,regs,idx,mem,low⟩
  obtain ⟨done,he,h⟩:=simulate_execute candidate t initial {copied with pc:=0} v start ev
  have hh:=simulate_halted candidate v done h hv
  have dim : done.indices 30=n := (execute_keeps_index _ 30 _ _ _ (saved_dimension candidate 0) he).trans saved
  have prep : execute (program publish) publish.length {done with pc:=0}=some (published done) ∧
      Halted (program publish) (published done) := by
    have p:=program_correct publish {done with pc:=0} rfl
    exact ⟨by simpa only [published] using p.1,by simpa only [published] using p.2.1⟩
  have finish:=delta_execute (published done)
  let total:=tc+1+(2*t+1+(publish.length+1+(2+1+0)))
  have trace : ChainExecution (sources candidate) initial total (counted (published done)) :=
    .cons _ _ _ copied _ tc _ ec hc
      (.cons _ _ copied done _ _ _ he hh
        (.cons _ _ done (published done) _ _ _ prep.1 prep.2
          (.cons _ [] (published done) _ _ 2 0 finish.1 finish.2 (.nil _))))
  have exec:=NLARootChargedChainEndpoint.chain_executes (sources candidate) (endPc candidate)
    (by simp [sources]) initial _ total rfl trace
  let out:={counted (published done) with pc:=endPc candidate}
  have runOutput : execute (fixedProgram candidate) total initial=some out := exec
  have stopped : Halted (fixedProgram candidate) out := fixed_halted candidate _ rfl
  have fields : out.indices 0=done.indices 30 ∧ out.indices 15=2 ∧
      out.indices 16=done.indices 0+done.indices (bank 1301) ∧
      out.indices 17=done.indices 0+done.indices (bank 1302) ∧
      out.indices 18=done.indices 0+done.indices (bank 115022) ∧
      out.indices 31=out.indices 16+out.indices 17+out.indices 18+6*(out.indices 0*out.indices 0)+2*out.indices 0+2 ∧
      out.memory=done.memory ∧ out.registers 89=done.memory 1 := published_values done
  clear_value out
  rcases fields with ⟨nOut,aOut,xOut,wOut,zOut,cap,mOut,dOut⟩
  rw [dim] at nOut
  rw [nOut] at cap
  rw [h.base,h.idx] at xOut wOut zOut
  have deltaOriginal : out.registers 89=delta := by
    rw [dOut,h.memoryBelow 1 (by dsimp [k,NLALiteralInputCopy.length];omega)]
    exact NLARootManuscriptInitialization.initialState_memory_one n A delta
  have originalMatrix : readMatrix out.memory (out.indices 15) n=A := by
    rw [mOut,aOut,NLARootSeedTriangularViews.readMatrix_prefix_eq n 2 k done.memory initial.memory
      (by dsimp [k,NLALiteralInputCopy.length];omega) h.memoryBelow]
    exact (NLARootSeedLiteralPrelude.literal_inputs n A delta).2.2.2
  have X : readMatrix out.memory (out.indices 16) n=readMatrix v.memory (v.indices 1301) n := by
    rw [mOut,xOut]
    exact shift_readMatrix done v k n _ h.memory
  have W : readMatrix out.memory (out.indices 17) n=readMatrix v.memory (v.indices 1302) n := by
    rw [mOut,wOut]
    exact shift_readMatrix done v k n _ h.memory
  have Z : (fun i : Fin n=>NLAPolynomialDegree.readComplex out.memory (out.indices 18) i.val)=
      NLARootLiteralInitialNormalizedAdoption.queries n v := by
    rw [mOut,zOut]
    exact shift_queries done v k _ n h.memory
  obtain ⟨ba,bx,bw,bz,bf⟩:=frontier_bounds n (out.indices 16) (out.indices 17) (out.indices 18)
  rw [←cap] at ba bx bw bz bf
  refine ⟨total,out,runOutput,stopped,nOut,aOut,deltaOriginal,by simpa only [aOut] using ba,bx,bw,bz,bf,originalMatrix,?_⟩
  try dsimp only
  rw [X,W,Z]
  exact ⟨E,small,inj,hXW,hWX,diag,gap⟩

end NLALiteralCandidateAssemblyInput
end
