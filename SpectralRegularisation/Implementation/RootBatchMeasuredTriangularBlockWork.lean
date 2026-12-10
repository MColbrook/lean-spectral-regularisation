module

public import SpectralRegularisation.Implementation.RootBatchScaledAssemblyScanWork
public import SpectralRegularisation.Implementation.RootBatchPackedAssemblyErrorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient

def packedBlockProgram := sequenceProgram (componentChain fourCalls) assemblyScan

/-- The four packed real matrix-vector products and one assembly traverse are
one real-RAM program. Each final complex word is the scaled value of the four
physical component words of the same row. -/
theorem packed_block {N b rows w : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (a : MachineState) (pc : a.pc=0) (scene : ComplexGroup a N b rows w mat)
    (start : a.indices 132752=0) (one : a.indices 132758=1) :
    ∃ t f,execute packedBlockProgram t a=some f ∧ Halted packedBlockProgram f ∧
      t≤4*(w*(7*(26*b)+37)+rows*(7*(26*b)+27)+34)+30*rows+2 ∧
      f.indices 31=a.indices 31+4*(w+rows) ∧
      (∀ i<rows,∃ v : ℂ,complexWord f.memory (f.indices 31+2*i)=(a.registers 132799:ℂ)*v ∧
        ‖v-trueComplexProduct a w mat i‖≤4*rowTolerance N b) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) := by
  obtain ⟨t,g,prod,hp,cost,top,keep,values⟩:=four_complex_components a pc scene
  let c:={g with pc:=0}
  have fr : GroupFrame a c:=⟨keep.ix,keep.reg,keep.old,keep.frontier⟩
  have front : c.indices 31=a.indices 31+4*(w+rows):=top
  have vals : ∀ (k : Fin 4) i,i<rows → |c.memory (a.indices 31+k.val*(w+rows)+w+i)-componentValue a w mat i k|≤rowTolerance N b:=values
  obtain ⟨u,f,scan,hs,bound,ff,computed,saved⟩:=block_scan c rfl rows ((fr.ix _ (by decide)).trans scene.parameters.height)
    ((fr.ix _ (by decide)).trans start) ((fr.ix _ (by decide)).trans one)
    (fun i hi=>(component_word_addresses scene.parameters fr front i hi).2)
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ prod hp scan,halted_sequence _ _ _ hs,by omega,ff.trans front,?_,?_⟩
  · intro i hi
    refine ⟨packedNumber (rowSnapshot c i),?_,packed_number_error mat scene.parameters fr front vals i hi⟩
    change complexWord f.memory (f.indices 31+2*i)=_
    rw [ff];simpa only [blockAddr,blockValue,fr.reg 132799 (by decide)] using computed i hi
  · intro x hx;exact (saved x (hx.trans_le fr.frontier)).trans (fr.old x hx)

/-- The triangular block is stored at quarter scale. The assembly loop restores
the factor four and propagates the actual vector's input error. -/
theorem triangular_block {N b rows w : ℕ} {mat : Bool→ℕ→ℕ→ℝ}
    (a : MachineState) (pc : a.pc=0) (scene : ComplexGroup a N b rows w mat)
    (start : a.indices 132752=0) (one : a.indices 132758=1)
    (gain : a.registers 132799=4) (n2 : 2≤N) (y : ℕ→ℂ)
    (input : ∀ j<w,‖splitInput a j-y j‖≤1/(1000000*(N:ℝ)^12)) :
    ∃ t f,execute packedBlockProgram t a=some f ∧ Halted packedBlockProgram f ∧
      t≤4*(w*(7*(26*b)+37)+rows*(7*(26*b)+27)+34)+30*rows+2 ∧
      f.indices 31=a.indices 31+4*(w+rows) ∧
      (∀ i<rows,‖complexWord f.memory (f.indices 31+2*i)-4*referenceDot mat y w i‖≤1/(100000*(N:ℝ)^10)) ∧
      (∀ x,x<a.indices 31 → f.memory x=a.memory x) := by
  obtain ⟨t,f,ex,hh,cost,top,vals,old⟩:=packed_block a pc scene start one
  refine ⟨t,f,ex,hh,cost,top,?_,old⟩;intro i hi
  obtain ⟨v,word,err⟩:=vals i hi
  rw [word,gain];push_cast
  exact propagated_block_error a N b w i n2 scene.parameters.small scene.parameters.budget mat y v
    (fun p j hj=>scene.entries p i hi j hj) err input
end NLARootBatch.Packed
end
