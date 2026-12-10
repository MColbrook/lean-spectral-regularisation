module

public import SpectralRegularisation.Implementation.RootBatchReferenceThinPublishedFieldsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceThinActualPowersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.Packed NLABalancedRecoveryStageSequence

def publishThinGroup (left : Bool) := sequenceProgram prepareThinPowers (publishThinFields left)

structure ThinRecord (ptr b rows : ℕ) (a f : MachineState) : Prop where
  rank : f.memory ptr=(a.indices 132853:ℝ)
  col : ∀ p:Bool,f.memory (ptr+(if p then 4 else 3))=(a.indices (planeColumn p):ℝ)
  bias : ∀ p:Bool,f.memory (ptr+(if p then 6 else 5))=(a.indices (planeBias p):ℝ)
  poles : f.memory (ptr+7)=(a.indices 132751:ℝ)
  raw : f.memory (ptr+8)=(a.indices 132754:ℝ)
  thin : f.memory (ptr+9)=(a.indices 132780:ℝ)
  place : f.memory (ptr+18)=((2^(26*b):ℕ):ℝ)^rows
  scale : f.memory (ptr+19)=groupScale b
  frame : ∀ x,(∀ i,isThinOffset i → x≠ptr+i) → f.memory x=a.memory x
  front : f.indices 31=a.indices 31

theorem publish_thin_group (left : Bool) (a : MachineState) (pc : a.pc=0) (b rows : ℕ)
    (bits : a.indices 132702=b) (size : a.indices 132852=rows) :
    ∃ f,execute (publishThinGroup left) (6*b+3*rows+102) a=some f ∧ Halted (publishThinGroup left) f ∧
      ThinRecord (descriptorPointer left a) b rows a f := by
  obtain ⟨g,ex,hg,scale,place,mem,low,high⟩:=prepare_thin_powers a pc b rows bits size
  let c:MachineState:={g with pc:=0}
  obtain ⟨f,ep,hp,rec⟩:=publish_thin_fields left c rfl
  have addr : descriptorPointer left c=descriptorPointer left a := by
    unfold descriptorPointer
    rw [show c.indices (descriptorBasePort left)=a.indices (descriptorBasePort left) from high _ (by cases left <;> decide)]
    rw [show c.indices 181220=a.indices 181220 from high _ (by decide)]
  have run:=execute_sequence _ _ _ _ _ _ _ ex hg ep
  change execute (publishThinGroup left) (6*b+3*rows+32+1+69) a=_ at run
  rw [show 6*b+3*rows+32+1+69=6*b+3*rows+102 by omega] at run
  rw [addr] at rec
  refine ⟨_,run,halted_sequence _ _ _ hp,⟨rec.rank.trans ?_,?_,?_,rec.poles.trans ?_,rec.raw.trans ?_,rec.thin.trans ?_,
    rec.place.trans place,rec.scale.trans scale,?_,rec.front.trans (low _ (by decide))⟩⟩
  · exact congrArg (fun k:ℕ=>(k:ℝ)) (low _ (by decide))
  · intro p;exact (rec.col p).trans (congrArg (fun k:ℕ=>(k:ℝ)) (low _ (by cases p <;> decide)))
  · intro p;exact (rec.bias p).trans (congrArg (fun k:ℕ=>(k:ℝ)) (low _ (by cases p <;> decide)))
  · exact congrArg (fun k:ℕ=>(k:ℝ)) (low _ (by decide))
  · exact congrArg (fun k:ℕ=>(k:ℝ)) (low _ (by decide))
  · exact congrArg (fun k:ℕ=>(k:ℝ)) (low _ (by decide))
  · intro x hx;exact (rec.frame x hx).trans (congrFun mem x)
end NLARootBatch.ReferenceTransport
end
