module

/- Actual ordinary prefix integration and caller interfaces. No integral
   coefficient table, nonzero denominator or execution witness is supplied. -/
public import SpectralRegularisation.Implementation.PolynomialIntegrationLoopWork
public import SpectralRegularisation.Implementation.PolynomialPrefixIntegralWork

@[expose] public section

noncomputable section
namespace NLAPolynomialIntegrationProgram
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAPolynomialIntegrationMachine NLAPolynomialIntegrationLoop NLAPolynomialPrefixIntegral

theorem integrationProgram_in_caller (before after : Program) (stop : Instruction)
    (N source output : ℕ) (c : ℕ→ℂ)
    (hSeparate : source+2*N≤output ∨ output+2*(N+1)≤source) (s : MachineState)
    (hpc : s.pc=before.length) (hCount : s.indices 0=N) (hSource : s.indices 15=source) (hOutput : s.indices 16=output)
    (hWords : ∀ i<N, readComplex s.memory source i=c i) :
    ∃ ticks final, execute (embedProgram before integrationProgram after stop) ticks s=some final ∧
      (embedProgram before integrationProgram after stop)[final.pc]?=some stop ∧ final.pc=before.length+26 ∧
      ticks≤14*N+13 ∧ final.indices 0=N+1 ∧ readComplex final.memory output 0=0 ∧
      (∀ i<N, readComplex final.memory output (i+1)=c i/((i+1:ℕ):ℂ)) ∧
      (∀ z, z<output ∨ output+2*(N+1)≤z → final.memory z=s.memory z) ∧
      (∀ r, 7≤r → final.indices r=s.indices r) ∧ (∀ r, 3≤r → final.registers r=s.registers r) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨ticks,result,he,hh,hp,ht,hCountFinal,hZero,hw,hm,hi,hr⟩ :=
    integrationProgram_correct N source output c hSeparate initial rfl hCount hSource hOutput hWords
  have hStart : relocateState before.length initial=s := by
    change {s with pc := before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have heCaller := embedProgram_execute before integrationProgram after stop ticks initial result he
  rw [hStart] at heCaller
  exact ⟨ticks,relocateState before.length result,heCaller,embedProgram_halt_target before integrationProgram after stop result hh,
    by change before.length+result.pc=_;rw [hp],ht,hCountFinal,hZero,hw,hm,hi,hr⟩

theorem integrationProgram_polynomial_correct (N source output : ℕ) (p : Polynomial ℂ)
    (hSeparate : source+2*N≤output ∨ output+2*(N+1)≤source) (s : MachineState)
    (hpc : s.pc=0) (hCount : s.indices 0=N) (hSource : s.indices 15=source) (hOutput : s.indices 16=output)
    (hWords : ∀ i<N, readComplex s.memory source i=p.coeff i) :
    (integratePrefix N p).degree<((N+1:ℕ):WithBot ℕ) ∧
    ∃ ticks final, execute integrationProgram ticks s=some final ∧ Halted integrationProgram final ∧
      final.pc=26 ∧ ticks≤14*N+13 ∧ final.indices 0=N+1 ∧
      (∀ i<N+1, readComplex final.memory output i=(integratePrefix N p).coeff i) ∧
      (∀ z, z<output ∨ output+2*(N+1)≤z → final.memory z=s.memory z) ∧
      (∀ r, 7≤r → final.indices r=s.indices r) ∧ (∀ r, 3≤r → final.registers r=s.registers r) := by
  obtain ⟨ticks,final,he,hh,hp,ht,hCountFinal,hZero,hw,hm,hi,hr⟩ :=
    integrationProgram_correct N source output p.coeff hSeparate s hpc hCount hSource hOutput hWords
  refine ⟨integratePrefix_degree N p,ticks,final,he,hh,hp,ht,hCountFinal,?_,hm,hi,hr⟩
  intro i hi'
  cases i with
  | zero => exact hZero.trans (NLAPolynomialPrefixIntegral.coeff_zero N p).symm
  | succ i =>
    rw [NLAPolynomialPrefixIntegral.coeff_succ,ite_eq_left (by omega : i<N)]
    exact hw i (by omega)

theorem integrationProgram_polynomial_in_caller (before after : Program) (stop : Instruction)
    (N source output : ℕ) (p : Polynomial ℂ)
    (hSeparate : source+2*N≤output ∨ output+2*(N+1)≤source) (s : MachineState)
    (hpc : s.pc=before.length) (hCount : s.indices 0=N) (hSource : s.indices 15=source) (hOutput : s.indices 16=output)
    (hWords : ∀ i<N, readComplex s.memory source i=p.coeff i) :
    (integratePrefix N p).degree<((N+1:ℕ):WithBot ℕ) ∧
    ∃ ticks final, execute (embedProgram before integrationProgram after stop) ticks s=some final ∧
      (embedProgram before integrationProgram after stop)[final.pc]?=some stop ∧ final.pc=before.length+26 ∧
      ticks≤14*N+13 ∧ final.indices 0=N+1 ∧
      (∀ i<N+1, readComplex final.memory output i=(integratePrefix N p).coeff i) ∧
      (∀ z, z<output ∨ output+2*(N+1)≤z → final.memory z=s.memory z) ∧
      (∀ r, 7≤r → final.indices r=s.indices r) ∧ (∀ r, 3≤r → final.registers r=s.registers r) := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨hDegree,ticks,result,he,hh,hp,ht,hCountFinal,hw,hm,hi,hr⟩ :=
    integrationProgram_polynomial_correct N source output p hSeparate initial rfl hCount hSource hOutput hWords
  have hStart : relocateState before.length initial=s := by
    change {s with pc := before.length+0}=s
    rw [Nat.add_zero,←hpc]
  have heCaller := embedProgram_execute before integrationProgram after stop ticks initial result he
  rw [hStart] at heCaller
  exact ⟨hDegree,ticks,relocateState before.length result,heCaller,embedProgram_halt_target before integrationProgram after stop result hh,
    by change before.length+result.pc=_;rw [hp],ht,hCountFinal,hw,hm,hi,hr⟩

end NLAPolynomialIntegrationProgram
