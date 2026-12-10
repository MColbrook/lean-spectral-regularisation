module

public import SpectralRegularisation.Implementation.RootBatchReferenceThinDescriptorPortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.Packed NLABalancedRecoveryStageSequence NLANaturalIndexCode

abbrev isThinOffset (i : ℕ) : Prop := i = 0 ∨ (3 ≤ i ∧ i ≤ 9) ∨ i = 18 ∨ i = 19
def publishThinFields (left : Bool) := sequenceProgram (program (bindThinDescriptor left)) saveThinFields

structure PublishedThin (ptr : ℕ) (a f : MachineState) : Prop where
  rank : f.memory ptr=(a.indices 132853:ℝ)
  col : ∀ p:Bool,f.memory (ptr+(if p then 4 else 3))=(a.indices (planeColumn p):ℝ)
  bias : ∀ p:Bool,f.memory (ptr+(if p then 6 else 5))=(a.indices (planeBias p):ℝ)
  poles : f.memory (ptr+7)=(a.indices 132751:ℝ)
  raw : f.memory (ptr+8)=(a.indices 132754:ℝ)
  thin : f.memory (ptr+9)=(a.indices 132780:ℝ)
  place : f.memory (ptr+18)=a.registers 132733
  scale : f.memory (ptr+19)=a.registers 132734
  frame : ∀ x,(∀ i,isThinOffset i → x≠ptr+i) → f.memory x=a.memory x
  front : f.indices 31=a.indices 31

theorem publish_thin_fields (left : Bool) (a : MachineState) (pc : a.pc=0) :
    ∃ f, execute (publishThinFields left) 69 a=some f ∧ Halted (publishThinFields left) f ∧
      PublishedThin (descriptorPointer left a) a f := by
  obtain ⟨g,e,h,v⟩:=bind_thin_descriptor left a pc
  let c:MachineState:={g with pc:=0}
  obtain ⟨f,w,hw,nat,real,keep,ix,re,top⟩:=save_thin_fields c rfl
  have idx:=v.pointer
  have N (o k : ℕ) (mem : (o,k)∈thinNaturalFields) : f.memory (descriptorPointer left a+o)=(g.indices k:ℝ):=by
    change c.indices 133005=descriptorPointer left a at idx
    simpa only [idx] using nat (o,k) mem
  have R (o k : ℕ) (mem : (o,k)∈thinRealFields) : f.memory (descriptorPointer left a+o)=a.registers k:=by
    change c.indices 133005=descriptorPointer left a at idx
    have r:=real (o,k) mem
    change f.memory (c.indices 133005+o)=g.registers k at r
    rwa [idx,v.reals] at r
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ e h w,halted_sequence _ _ _ hw,⟨?_,?_,?_,?_,?_,?_,R 18 132733 (by decide),R 19 132734 (by decide),?_,top.trans (v.indices _ (by decide))⟩⟩
  · change f.memory (descriptorPointer left a)=(a.indices 132853:ℝ)
    simpa only [Nat.add_zero,v.rank] using N 0 132700 (by decide)
  · intro p;cases p
    · exact (N 3 132707 (by decide)).trans (congrArg (fun k:ℕ=>(k:ℝ)) (v.col false))
    · exact (N 4 132708 (by decide)).trans (congrArg (fun k:ℕ=>(k:ℝ)) (v.col true))
  · intro p;cases p
    · exact (N 5 132709 (by decide)).trans (congrArg (fun k:ℕ=>(k:ℝ)) (v.bias false))
    · exact (N 6 132710 (by decide)).trans (congrArg (fun k:ℕ=>(k:ℝ)) (v.bias true))
  · exact (N 7 132751 (by decide)).trans (congrArg (fun k:ℕ=>(k:ℝ)) (v.indices _ (by decide)))
  · exact (N 8 132754 (by decide)).trans (congrArg (fun k:ℕ=>(k:ℝ)) (v.indices _ (by decide)))
  · exact (N 9 132780 (by decide)).trans (congrArg (fun k:ℕ=>(k:ℝ)) (v.indices _ (by decide)))
  · intro x hx
    have natOffsets : ∀ z∈thinNaturalFields,isThinOffset z.1:=by decide +kernel
    have realOffsets : ∀ z∈thinRealFields,isThinOffset z.1:=by decide +kernel
    apply Eq.trans (keep x _ _) (congrFun v.memory x)
    · intro z hz;change x≠g.indices 133005+z.1;rw [idx];exact hx _ (natOffsets z hz)
    · intro z hz;change x≠g.indices 133005+z.1;rw [idx];exact hx _ (realOffsets z hz)
end NLARootBatch.ReferenceTransport
end
