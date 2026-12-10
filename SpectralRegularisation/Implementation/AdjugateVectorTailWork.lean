module

public import SpectralRegularisation.Implementation.AdjugateVectorPairWork
public import SpectralRegularisation.Implementation.AdjugateVectorReturnWork

@[expose] public section

noncomputable section
namespace NLAAdjugateVectorTail
open DeterministicSpectralRegularisation NLAAdjugateVectorProgram NLAAdjugateVectorCache NLAAdjugateVectorStage NLAAdjugateVectorLayout NLAAdjugateVectorScalar NLAAdjugateVectorPair NLAAdjugateVectorReturn

structure TailPost (k output row col flag : ℕ) (initial final : MachineState) : Prop where
 order : final.indices 0=k
 selectedRow : final.indices 1=row
 selectedCol : final.indices 2=col
 flag : final.indices 3=flag
 adjugateBase : final.indices 15=output
 rightPointer : final.indices 16=rightBase k output
 leftPointer : final.indices 17=leftBase k output
 endPointer : final.indices 18=vectorEnd k output
 maximum : final.registers 0=initial.registers 40
 column : ∀ i<k,∀ z<2,final.memory (rightBase k output+2*i+z)=initial.memory (output+2*(i*k+col)+z)
 row : ∀ j<k,∀ z<2,final.memory (leftBase k output+2*j+z)=initial.memory (output+2*(row*k+j)+z)
 memoryFrame : ∀ z,z<rightBase k output ∨ vectorEnd k output≤z → final.memory z=initial.memory z
 indexFrame : ∀ i,55100 ≤ i → final.indices i=initial.indices i
 realFrame : ∀ i,41 ≤ i → final.registers i=initial.registers i

theorem tail_zero (output row col flag : ℕ) (s : MachineState)
 (hp : s.pc=address 3) (hc : Cached 0 output row col flag s) :
 ∃ ticks t,execute vectorProgram ticks s=some t ∧ Halted vectorProgram t ∧
 ticks≤40*0+94 ∧ TailPost 0 output row col flag s t := by
 let a : MachineState:={s with pc:=address 8}
 have hb:=branch_zero output row col flag s hp hc
 change execute vectorProgram 1 s=some a at hb
 have hca : Cached 0 output row col flag a:=cached_pc 0 output row col flag (address 8) s hc
 obtain ⟨t,he,hh,h0,h1,h2,h3,h15,h16,h17,h18,hv,hm,hi,hr⟩:=return_execute 0 output row col flag a rfl hca
 refine ⟨12,t,?_,hh,by omega,?_⟩
 · rw [show 12=1+11 by decide,execute_add,hb,Option.bind_some]
   exact he
 · refine ⟨h0,h1,h2,h3,h15,h16,h17,h18,hv,?_,?_,?_,hi,hr⟩
   · intro i hi
     omega
   · intro j hj
     omega
   · intro z hz
     exact congrFun hm z

theorem tail_positive (k output row col flag : ℕ) (s : MachineState)
 (hp : s.pc=address 3) (hc : Cached k output row col flag s)
 (hk : 0<k) (hrow : row<k) (hcol : col<k) :
 ∃ ticks t,execute vectorProgram ticks s=some t ∧ Halted vectorProgram t ∧
 ticks≤40*k+94 ∧ TailPost k output row col flag s t := by
 let a : MachineState:={s with pc:=address 4}
 have hb:=branch_positive k output row col flag s hp hc hk
 change execute vectorProgram 1 s=some a at hb
 have hca : Cached k output row col flag a:=cached_pc k output row col flag (address 4) s hc
 obtain ⟨tp,b,hep,hpb,htp,hpair⟩:=pair_execute k output row col flag a rfl hca hk hrow hcol
 obtain ⟨t,he,hh,h0,h1,h2,h3,h15,h16,h17,h18,hv,hm,hi,hr⟩:=return_execute k output row col flag b hpb hpair.cached
 refine ⟨1+(tp+11),t,?_,hh,by omega,?_⟩
 · rw [execute_add,hb,Option.bind_some,execute_add,hep,Option.bind_some]
   exact he
 · refine ⟨h0,h1,h2,h3,h15,h16,h17,h18,?_,?_,?_,?_,?_,?_⟩
   · exact hv.trans (hpair.realFrame 40 (by decide))
   · intro i hi z hz
     exact (congrFun hm _).trans (hpair.column i hi z hz)
   · intro j hj z hz
     exact (congrFun hm _).trans (hpair.row j hj z hz)
   · intro z hz
     exact (congrFun hm z).trans (hpair.memoryFrame z hz)
   · intro i hi'
     exact (hi i hi').trans (hpair.indexFrame i hi')
   · intro i hi'
     exact (hr i hi').trans (hpair.realFrame i (by omega))

theorem tail_execute (k output row col flag : ℕ) (s : MachineState)
 (hp : s.pc=address 3) (hc : Cached k output row col flag s)
 (hValid : 0<k → row<k ∧ col<k) :
 ∃ ticks t,execute vectorProgram ticks s=some t ∧ Halted vectorProgram t ∧
 ticks≤40*k+94 ∧ TailPost k output row col flag s t := by
 by_cases hz : k=0
 · subst k
   exact tail_zero output row col flag s hp hc
 · have hk : 0<k:=by omega
   exact tail_positive k output row col flag s hp hc hk (hValid hk).1 (hValid hk).2

end NLAAdjugateVectorTail
end
