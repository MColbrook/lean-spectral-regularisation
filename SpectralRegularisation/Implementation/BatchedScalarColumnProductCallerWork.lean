module

public import SpectralRegularisation.Implementation.BatchedScalarColumnProductExecutionWork

@[expose] public section

noncomputable section
namespace NLABatchedScalarColumnProductCaller
open DeterministicSpectralRegularisation NLABatchedScalarColumnProductData
open NLABatchedScalarColumnProductExecution
variable {q R : ℕ}

theorem program_in_caller (before after : Program) (stop : Instruction)
    (K : ℕ) (scheme : NLAFixedRankMatrix.Scheme q R)
    (hK : 2 ≤ K) (hq : 2 ≤ q) (L : Layout) (s : MachineState)
    (hpc : s.pc=before.length) (hi : Inputs L s)
    (hKeep : L.keep ≤ 2*L.count+1)
    (hLeft : L.left+2*(L.rows*(L.inner*L.count)+L.inner*L.count+L.count) ≤ L.arena)
    (hRight : L.right+2*(L.inner*L.count+2*L.count) ≤ L.arena)
    (hBefore : L.output+2*(L.rows*L.keep+2*L.keep) ≤ L.arena)
    (hLeftInput : L.left+2*((L.rows*L.inner)*L.count) ≤ L.output)
    (hRightInput : L.right+2*(L.inner*L.count) ≤ L.output) :
    ∃ ticks t,execute (embedProgram before (program K scheme) after stop) ticks s=some t ∧
      (embedProgram before (program K scheme) after stop)[t.pc]?=some stop ∧
      ticks ≤ clock K q R L ∧ t.indices 0=L.rows ∧ t.indices 2=L.keep ∧
      t.indices 15=L.output ∧ t.indices 16=L.output+2*(L.rows*L.keep) ∧
      (∀ row<L.rows,∀ k<L.keep,NLAPolynomialDegree.readComplex t.memory L.output (row*L.keep+k)=
        (productPolynomial L s.memory row).coeff k) ∧
      (∀ z,(z<L.output ∨ L.output+2*(L.rows*L.keep) ≤ z) →
        (z<L.arena ∨ NLAPolynomialTallSkinnyInnerLoop.arenaEnd K q R (gridLayout L) ≤ z) →
          t.memory z=s.memory z) ∧
      (∀ i,28310 ≤ i → t.indices i=s.indices i) ∧
      (∀ i,32 ≤ i → t.registers i=s.registers i) := by
  let initial : MachineState:={s with pc:=0}
  have hi' : Inputs L initial := ⟨hi.rows_eq,hi.inner_eq,hi.count_eq,hi.keep_eq,
    hi.left_eq,hi.right_eq,hi.output_eq,hi.arena_eq⟩
  obtain ⟨ticks,u,eu,hu,cu,p0,p2,p15,p16,values,memory,indices,reals⟩:=
    program_correct K scheme hK hq L initial rfl hi' hKeep hLeft hRight hBefore hLeftInput hRightInput
  have hStart : relocateState before.length initial=s := by
    cases s
    simp_all only [initial,relocateState,Nat.add_zero]
  refine ⟨ticks,relocateState before.length u,?_,?_,cu,p0,p2,p15,p16,values,memory,indices,reals⟩
  · simpa only [hStart] using embedProgram_execute before (program K scheme) after stop ticks initial u eu
  · exact embedProgram_halt_target before (program K scheme) after stop u hu

end NLABatchedScalarColumnProductCaller
