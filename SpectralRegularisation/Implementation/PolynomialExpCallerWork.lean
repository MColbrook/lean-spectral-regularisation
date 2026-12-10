module

public import SpectralRegularisation.Implementation.PolynomialExpExecutionWork

@[expose] public section

noncomputable section
set_option maxRecDepth 8192
namespace NLAPolynomialExpCaller
open DeterministicSpectralRegularisation NLAPolynomialDegree Polynomial
open NLAPolynomialExpProgram NLAPolynomialExpLayout NLAPolynomialExpExecution

theorem root_length (k : ℕ) : (rootProgram k).length=address k 27+1 := by
  have hAfter : afterBlocks k 27=[] := by
    change (List.drop 28 (List.range 28)).flatMap (block k)=[]
    rw [show List.drop 28 (List.range 28)=[] by decide]
    rfl
  rw [root_split k 27 (by decide),hAfter]
  simp only [List.length_append,beforeBlocks_length k 27 (by decide),block,List.length_singleton,List.length_nil,Nat.add_zero]

theorem rootProgram_in_caller (before after : Program) (stop : Instruction)
    (k M N source output B : ℕ) (hk : 2≤k)
    (hSourceBefore : source+2*M≤B) (hOutputBefore : output+2*N≤B)
    (hSeparate : source+2*M≤output ∨ output+2*N≤source)
    (g : Polynomial ℂ) (hg : g.degree<(M:WithBot ℕ)) (hg0 : g.coeff 0=0)
    (s : MachineState) (hpc : s.pc=before.length) (hM : s.indices 0=M) (hN : s.indices 1=N)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) (hB : s.indices 17=B)
    (hWords : ∀ i<M, readComplex s.memory source i=g.coeff i) :
    let d := Nat.clog 2 (max M N)
    let P := 2^d
    ∃ ticks final, execute (embedProgram before (rootProgram k) after stop) ticks s=some final ∧
      (embedProgram before (rootProgram k) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address k 27 ∧ ticks≤expClock k M N ∧ final.indices 0=N ∧ final.indices 16=output ∧
      final.indices 5010=P ∧ final.indices 5018=workspaceEnd k P B ∧
      M≤P ∧ N≤P ∧ 0<P ∧ P<2*max 1 (max M N) ∧
      (∀ i<N, readComplex final.memory output i=(PowerSeries.trunc N (NLAFormalLogExp.expOf (g : PowerSeries ℂ))).coeff i) ∧
      (∀ i<M, readComplex final.memory source i=g.coeff i) ∧
      (∀ z, (z<output ∨ output+2*N≤z) → (z<B ∨ workspaceEnd k P B≤z) → final.memory z=s.memory z) ∧
      (∀ r, 5050≤r → final.indices r=s.indices r) ∧ (∀ r, 32≤r → final.registers r=s.registers r) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨ticks,result,he,hh,hp,ht,hCount,hOut,hCapacity,hEnd,hMP,hNP,hPositive,hUpper,hw,hInput,hm,hi,hr⟩ :=
    rootProgram_correct k M N source output B hk hSourceBefore hOutputBefore hSeparate g hg hg0 initial rfl
      hM hN hSource hOutput hB hWords
  have hStart : relocateState before.length initial=s := by
    change {s with pc := before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute before (rootProgram k) after stop ticks initial result he
  rw [hStart] at hTrace
  exact ⟨ticks,relocateState before.length result,hTrace,embedProgram_halt_target before (rootProgram k) after stop result hh,
    congrArg (before.length+·) hp,ht,hCount,hOut,hCapacity,hEnd,hMP,hNP,hPositive,hUpper,hw,hInput,hm,hi,hr⟩

end NLAPolynomialExpCaller
