module

public import SpectralRegularisation.Implementation.BrentKungPencilReductionRuntimeWork
public import SpectralRegularisation.Implementation.BrentKungPencilReductionCallerWork

@[expose] public section
noncomputable section
namespace NLABrentKungPencilReductionResult
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
  NLABrentKungPencilReductionProgram NLABrentKungPencilReductionSetup
  NLABrentKungPencilReductionCritical NLABrentKungPencilReductionExecution
  NLABrentKungPencilReductionRuntime

theorem reductionProgram_seven_in_caller (before after : Program) (stop : Instruction)
 (n psrc qsrc B : ℕ) (p q : Polynomial ℂ) (hp : p.Monic) (hDegree : p.natDegree=n)
 (hStrict : q.natDegree<p.natDegree)
 (initial : MachineState) (hpc : initial.pc=before.length) (hInputs : Inputs n psrc qsrc B initial)
 (hPBefore : psrc+2*(n+1)≤B) (hQBefore : qsrc+2*(n+1)≤B)
 (hPW : ∀ i<n+1,readComplex initial.memory psrc i=p.coeff i)
 (hQW : ∀ i<n+1,readComplex initial.memory qsrc i=q.coeff i) :
 ∃ ticks final,execute (embedProgram before (reductionProgram 7) after stop) ticks initial=some final ∧
 (embedProgram before (reductionProgram 7) after stop)[final.pc]?=some stop ∧
 final.pc=before.length+address 7 9 ∧ FactorTables n psrc qsrc B p q final ∧
 final.indices 33102<2*(n+1) ∧ final.indices 33104<2*(n+1) ∧
 (∀ x,x<B ∨ final.indices 33108≤x → final.memory x=initial.memory x) ∧
 (∀ r,33200≤r → final.indices r=initial.indices r) ∧
 (∀ r,70≤r → final.registers r=initial.registers r) ∧
 (ticks:ℝ)≤clockConstant*((Nat.clog 2 (rateSize n):ℝ)+2)^3*(rateSize n:ℝ)^(8/7:ℝ) := by
 obtain ⟨ticks,final,he,hstop,hpcF,tables,hNF,hNV,hm,hi,hr,ht⟩:=
   NLABrentKungPencilReductionCaller.reductionProgram_in_caller before after stop 7 n psrc qsrc B (by decide)
     p q hp hDegree hStrict initial hpc hInputs hPBefore hQBefore hPW hQW
 have hd : (gcd p q).natDegree≤n := by
   rw [←hDegree];exact natDegree_le_of_dvd (gcd_dvd_left p q) hp.ne_zero
 exact ⟨ticks,final,he,hstop,hpcF,tables,hNF,hNV,hm,hi,hr,
   ht.trans (preprocessing_clock_bound n (gcd p q).natDegree (final.indices 33102) (final.indices 33104) hd hNF hNV)⟩

end NLABrentKungPencilReductionResult
