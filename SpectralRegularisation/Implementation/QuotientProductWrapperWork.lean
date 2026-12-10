module

public import SpectralRegularisation.Implementation.QuotientProductWrapperZeroWork
public import SpectralRegularisation.Implementation.QuotientProductWrapperRuntimeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductWrapper
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientProductWrapperProgram NLAQuotientProductWrapperCalls
open NLAQuotientProductWrapperPositive NLAQuotientProductWrapperZero
open NLAQuotientProductWrapperGeometry NLAQuotientProductWrapperRuntime

theorem length_three {α : Type*} (a b c : List α) :
    (a++b++c).length=a.length+b.length+c.length := by simp only [List.length_append]

theorem program_length : wrapperProgram.length=address 13+1 := by
 have ha : afterBlocks 13=[] := by rfl
 have hb : (block 13).length=1 := by rfl
 have hbefore:=beforeBlocks_length 13 (by decide)
 have hs0:=congrArg List.length (program_split 13 (by decide))
 have hlen:=length_three (beforeBlocks 13) (block 13) (afterBlocks 13)
 have hi:=congrArg₂ (fun (x y : ℕ)=>x+y) (congrArg₂ (fun (x y : ℕ)=>x+y) hbefore hb) (congrArg List.length ha)
 have hs:=hs0.trans (hlen.trans hi)
 omega

theorem last_address : address 13=wrapperProgram.length-1 := by
 rw [program_length]
 omega

theorem wrapperProgram_correct (P a b out : ℕ) (p q : Polynomial ℂ) (s : MachineState)
    (hp : p.degree<(P:WithBot ℕ)) (hq : q.degree<(P:WithBot ℕ))
    (hA : Separated P a out) (hB : Separated P b out)
    (hpc : s.pc=0) (hP : s.indices 0=P) (ha : s.indices 15=a)
    (hb : s.indices 16=b) (ho : s.indices 17=out)
    (hwA : ∀i,i<P → readComplex s.memory a i=p.coeff i)
    (hwB : ∀i,i<P → readComplex s.memory b i=q.coeff i) :
    ∃ticks f,execute wrapperProgram ticks s=some f ∧ Halted wrapperProgram f ∧
      f.pc=wrapperProgram.length-1 ∧ Result P out p q s f ∧ ticks≤clock P := by
 by_cases hpos : 0<P
 · obtain ⟨ticks,f,he,hpcf,hr,hclock⟩:=
    positive_execution P a b out p q s hpos hp hq hA hB hpc hP ha hb ho hwA hwB
   have hupper:=NLAFixedArityToom.paddedCount_lt_radix_mul 2 P (by decide)
   rw [max_eq_right (by omega : 1≤P)] at hupper
   exact ⟨ticks,f,he,program_halted f hpcf,hpcf.trans last_address,hr,
    hclock.trans (positive_clock_bound P hpos hupper)⟩
 · have hz : P=0 := by omega
   rcases hz with rfl
   obtain ⟨f,he,hpcf,hr,hm⟩:=zero_execution a b out p q s hpc hP ha hb ho
   exact ⟨23,f,he,program_halted f hpcf,hpcf.trans last_address,hr,zero_clock_bound⟩

end NLAQuotientProductWrapper
