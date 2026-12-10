module

public import SpectralRegularisation.Implementation.QuotientProductDFSCallsWork
public import SpectralRegularisation.Implementation.QuotientProductDFSCachedWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSSmallCalls
open DeterministicSpectralRegularisation NLARootFFTIndexPrimitives
open NLAQuotientProductDFSProgram NLAQuotientProductDFSCalls

structure Frame (s u : MachineState) : Prop where
 memory_eq : u.memory=s.memory
 reals_eq : u.registers=s.registers
 indexFrame : ∀i,64000 ≤ i → u.indices i=s.indices i

theorem power_call (b next exponent : ℕ) (hb : b<40)
    (hBlock : block b=call b next powerProgram) (s : MachineState)
    (hp : s.pc=address b) (hn : s.indices 62300=exponent) :
    ∃u,execute dfsProgram (3*exponent+6) s=some u ∧ u.pc=address next ∧
      u.indices 62301=2^exponent ∧ Frame s u := by
 obtain ⟨z,he,hh,_hzpc,hv,_hc,hm,hr,hi⟩:=powerProgram_correct {s with pc:=0} rfl
 rw [show ({s with pc:=0}:MachineState).indices 62300=exponent from hn] at he hv
 let u:=callResult b next z
 refine ⟨u,?_,rfl,hv,hm,hr,?_⟩
 · have ht : 3*exponent+6=(3*exponent+5)+1 := by omega
   rw [ht]
   exact execute_call b next powerProgram hb hBlock s z hp _ he hh
 · intro i hii
   exact hi i (Or.inr (by omega))

theorem half_call (b next n : ℕ) (hb : b<40)
    (hBlock : block b=call b next halvingProgram) (s : MachineState)
    (hp : s.pc=address b) (hn : s.indices 62200=n) :
    ∃u,execute dfsProgram (3*(n/2)+7) s=some u ∧ u.pc=address next ∧
      u.indices 62201=n/2 ∧ u.indices 62202=n%2 ∧ Frame s u := by
 obtain ⟨z,he,hh,_hzpc,hq,hv,hm,hr,hi⟩:=halvingProgram_correct {s with pc:=0} rfl
 rw [show ({s with pc:=0}:MachineState).indices 62200=n from hn] at he hq hv
 let u:=callResult b next z
 refine ⟨u,?_,rfl,hq,hv,hm,hr,?_⟩
 · have ht : 3*(n/2)+7=(3*(n/2)+6)+1 := by omega
   rw [ht]
   exact execute_call b next halvingProgram hb hBlock s z hp _ he hh
 · intro i hii
   exact hi i (Or.inr (by omega))

theorem ordinal_call (b next q : ℕ) (hb : b<40)
    (hBlock : block b=call b next NLARootOrdinalDecoder.ordinalProgram)
    (s : MachineState) (hp : s.pc=address b) (hv : s.registers 0=(q:ℝ)) :
    ∃u,execute dfsProgram (3*q+5) s=some u ∧ u.pc=address next ∧ u.indices 1=q ∧
      u.memory=s.memory ∧ (∀i,64000 ≤ i → u.indices i=s.indices i) ∧
      (∀i,2 ≤ i → u.registers i=s.registers i) := by
 obtain ⟨z,he,hh,_hzpc,hq,_hone,_hrone,hm,hi,hr⟩:=
  NLARootOrdinalDecoder.ordinalProgram_correct q {s with pc:=0} rfl hv
 let u:=callResult b next z
 refine ⟨u,?_,rfl,hq,hm,?_,?_⟩
 · have ht : 3*q+5=(3*q+4)+1:=by omega
   rw [ht]
   exact execute_call b next NLARootOrdinalDecoder.ordinalProgram hb hBlock s z hp _ he hh
 · intro i hii
   exact hi i (by omega) (by omega)
 · intro i hii
   exact hr i (by omega)

theorem shape_call (b next h arena : ℕ) (hb : b<40)
    (hBlock : block b=call b next NLAQuotientProductShapeProgram.shapeProgram)
    (s : MachineState) (hp : s.pc=address b) (hh : s.indices 73100=h)
    (ha : s.indices 73102=arena) :
    ∃u,execute dfsProgram (NLAQuotientProductShapeRoot.shapeClock h+1) s=some u ∧
      u.pc=address next ∧ NLAQuotientProductShapeCached.Result h arena u ∧
      NLAQuotientProductShapeEffects.Effect s u := by
 obtain ⟨z,he,hhz,_hzpc,hr,hf⟩:=
  NLAQuotientProductShapeRoot.shapeProgram_correct h arena {s with pc:=0} rfl hh ha
 let u:=callResult b next z
 refine ⟨u,execute_call b next NLAQuotientProductShapeProgram.shapeProgram hb hBlock
   s z hp _ he hhz,rfl,?_,hf.memory_eq,hf.reals_eq,hf.indexFrame⟩
 exact NLAQuotientProductDFSCached.shape_transfer h arena z u hr (fun _ _=>rfl)

end NLAQuotientProductDFSSmallCalls
