module

public import SpectralRegularisation.Implementation.RootAssemblyQSquarePublicationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.FinalQ
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Packed
  NLAToomStridedGather NLARootBatch.TriangularPreparation

theorem build_final_q_record (left : Bool) (a : MachineState) (pc : a.pc=0) (n : ℕ) (n1:1≤n)
    (dim:a.indices 180000=n) (live:a.indices (qPort left)+2*(n*n)≤a.indices 31)
    (room:tailAddress left a+21≤a.indices 31)
    (unit:∀ i<n,∀ j<n,‖complexWord a.memory (a.indices (qPort left)) (j*n+i)‖≤1) :
    ∃ t f q,execute (finalQProgram left) t a=some f ∧ Halted (finalQProgram left) f ∧
      t≤600*(n+1)^2*(finalBits n+1)+136 ∧
      FinalQRecord n (finalBits n) (tailAddress left a) (f.indices 31) f.memory q
        (fun p i j=>complexPlane p (complexWord a.memory (a.indices (qPort left)) (j*n+i))) ∧
      (∀ p:Bool,a.indices 31≤q (if p then 4 else 3) ∧ a.indices 31≤q (if p then 6 else 5)) ∧
      (∀ k,7≤k → q k=0) ∧ f.indices 31=a.indices 31+4*(n*n)+6*n ∧
      (∀ y,y<a.indices 31 → (y<tailAddress left a ∨ tailAddress left a+21≤y) → f.memory y=a.memory y) ∧
      (∀ k,k∈persistentPorts → f.indices k=a.indices k) := by
  obtain ⟨t,g,go,hg,bank,preserved,clock⟩:=pack_square_q left a pc n n1 dim live unit
  let c:MachineState:={g with pc:=0}
  have addr:tailAddress left c=tailAddress left a:=by
    have pos : g.indices (descriptorArenaPort left)=a.indices (descriptorArenaPort left):=
      prepare_q_keeps left go _ (by cases left <;> decide)
    have count := prepare_q_keeps left go 180012 (by decide)
    change g.indices (descriptorArenaPort left)+21*g.indices 180012=_
    rw [pos,count];rfl
  have loc:=bank.address
  have scene:PackedSquare _ n (finalBits n) (a.indices 31) c:=
    ⟨bank.rows,bank.cols,bank.bits,bank.mesh,bank.limit,bank.radix,bank.place,
     ⟨loc.realBias,loc.realColumn,loc.imagBias,loc.imagColumn,loc.frontier⟩,bank.data,bank.bounds⟩
  obtain ⟨u,f,q,save,hf,price,r,fresh,unused,old,top⟩:=publish_square_record left c rfl n (finalBits n) (a.indices 31) _ scene n1 (final_bits_budget n) (addr ▸ room)
  rw [addr] at r old
  let e:=execute_sequence _ _ _ _ _ _ _ go hg save
  have run:execute (finalQProgram left) (t+1+u) a=some (relocateState (preparePackedQ left).length f):=e
  refine ⟨_,_,q,run,halted_sequence _ _ _ hf,by omega,r,fresh,unused,?_,?_,final_q_keeps left run⟩
  · change f.indices 31=_;rw [top];change g.indices 31=_
    rw [loc.frontier];ring
  · intro y hy away;exact (old y away).trans (preserved y hy)
end NLARootBatch.FinalQ
end
