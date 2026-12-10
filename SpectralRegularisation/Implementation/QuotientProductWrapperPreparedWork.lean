module

public import SpectralRegularisation.Implementation.QuotientProductWrapperPaddingWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductWrapperPrepared
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAQuotientProductWrapperProgram NLAQuotientProductWrapperCalls
open NLAQuotientProductWrapperCached NLAQuotientProductWrapperGeometry
open NLAQuotientProductWrapperEffects NLAQuotientProductWrapperPadding
open NLAQuotientPolynomialPackingInvariant

structure Ready (P a b out h N : ℕ) (p q : Polynomial ℂ)
    (initial final : MachineState) : Prop where
 cached : Cached P a b out h N final
 leftWords : ∀i,i<N → readComplex final.memory (out+4*P) i=p.coeff i
 rightWords : ∀i,i<N → readComplex final.memory (out+4*P+2*N) i=q.coeff i
 effect : Effect P out initial final

theorem input_words (P source out : ℕ) (p : Polynomial ℂ) (s f : MachineState)
    (hs : Separated P source out) (hf : Effect P out s f)
    (hw : ∀i,i<P → readComplex s.memory source i=p.coeff i) :
    ∀i,i<P → readComplex f.memory source i=p.coeff i := by
 intro i hi
 exact (frame_input_words P source out s f hs hf.memory i hi).trans (hw i hi)

theorem prepared_inputs (P a b out : ℕ) (p q : Polynomial ℂ) (s : MachineState)
    (hpos : 0<P) (hp : p.degree<(P:WithBot ℕ)) (hq : q.degree<(P:WithBot ℕ))
    (hA : Separated P a out) (hB : Separated P b out)
    (hpc : s.pc=0) (hP : s.indices 0=P) (ha : s.indices 15=a)
    (hb : s.indices 16=b) (ho : s.indices 17=out)
    (hwA : ∀i,i<P → readComplex s.memory a i=p.coeff i)
    (hwB : ∀i,i<P → readComplex s.memory b i=q.coeff i) :
    ∃ticks f,execute wrapperProgram ticks s=some f ∧ f.pc=address 8 ∧
      Ready P a b out (Nat.clog 2 P) (NLAFixedArityToom.paddedCount 2 P) p q s f ∧
      P ≤ NLAFixedArityToom.paddedCount 2 P ∧ NLAFixedArityToom.paddedCount 2 P<2*P ∧
      ticks ≤ 3*Nat.clog 2 P+38*NLAFixedArityToom.paddedCount 2 P+93 := by
 let h:=Nat.clog 2 P
 let N:=NLAFixedArityToom.paddedCount 2 P
 obtain ⟨t0,u,he0,hpc0,hcu,hPN,hupper,hef0,hclock0⟩:=
  begin_positive P a b out s hpos hpc hP ha hb ho
 have hspan:=all_spans_inside P N out hupper
 obtain ⟨t1,v,he1,hpc1,hcv,hw1,hm1,hef1,hclock1⟩:=
  pad_phase 4 5 6 76001 76004 P a b out h N a (out+4*P)
   (by decide) (by decide) rfl rfl p u hpc0 hcu hPN (by decide) (by decide)
   hcu.left_eq hcu.pad_eq (left_pad_separate P N a out hupper hA)
   (by omega) (by omega) hp (input_words P a out p s u hA hef0 hwA)
 have hefs1:=effect_trans P out s u v hef0 hef1
 obtain ⟨t2,f,he2,hpc2,hcf,hw2,hm2,hef2,hclock2⟩:=
  pad_phase 6 7 8 76002 76007 P a b out h N b (out+4*P+2*N)
   (by decide) (by decide) rfl rfl q v hpc1 hcv hPN (by decide) (by decide)
   hcv.right_eq hcv.rightPad_eq (right_pad_separate P N b out hupper hB)
   (by omega) (by omega) hq (input_words P b out q s v hB hefs1 hwB)
 refine ⟨t0+(t1+t2),f,?_,hpc2,?_,hPN,hupper,by omega⟩
 · rw [execute_add,he0,Option.bind_some,execute_add,he1,Option.bind_some,he2]
 · refine ⟨hcf,?_,hw2,effect_trans P out s v f hefs1 hef2⟩
   intro i hi
   have hh : readComplex f.memory (out+4*P) i=readComplex v.memory (out+4*P) i := by
    apply readComplex_congr_at <;> apply hm2 <;> omega
   exact hh.trans (hw1 i hi)

end NLAQuotientProductWrapperPrepared
