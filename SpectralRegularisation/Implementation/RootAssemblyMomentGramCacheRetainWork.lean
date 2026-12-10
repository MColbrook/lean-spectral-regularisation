module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheRequestedFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 28000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
def gramResultPort (left:Bool):ℕ:=if left then 186231 else 186230
def publishGramSide (left:Bool):List Assignment:=[.literal 186239 0,.add (gramResultPort left) 186215 186239]
def retainedGram (left:Bool):=sequenceProgram (requestedGram left) (program (publishGramSide left))
structure MeasuredTailGram (n d p:ℕ) (R:ℕ→ℕ→ℂ) (ptr:ℕ) (f:MachineState):Prop where
  span:ptr+2*(tailOrder (n-d)*tailOrder (n-d))≤f.indices 31
  entries:∀ i j:Fin (n-d),‖NLAPolynomialDegree.readComplex f.memory ptr (j.val*tailOrder (n-d)+i.val)-
    ((tailMatrix d n R)ᴴ*(tailMatrix d n R)) i j‖≤((2:ℝ)^p)⁻¹

theorem retain_measured_gram (side:Bool) (s:MachineState) (pc:s.pc=0) (n d p:ℕ) (R:ℕ→ℕ→ℂ)
    (n2:2≤n) (hd:d≤n) (dim:s.indices 180000=n) (count:s.indices 185150=d) (prec:s.indices 186203=p)
    (live:s.indices (gramRBank side)+2*(n*n)≤s.indices 31)
    (input:∀ i<n,∀ j<n,NLAPolynomialDegree.readComplex s.memory (s.indices (gramRBank side)) (j*n+i)=R i j)
    (bound:∀ i<n,∀ j<n,‖R i j‖≤4):
    ∃t f,execute (retainedGram side) t s=some f ∧ Halted (retainedGram side) f ∧
      t≤3*Nat.clog 2 (2*n)+18+4200*n*n*(momentPackingBits n p+1) ∧
      s.indices 31≤f.indices (gramResultPort side) ∧ MeasuredTailGram n d p R (f.indices (gramResultPort side)) f ∧
      f.indices 180000=n ∧ f.indices (oppositeBank side)=s.indices (oppositeBank side) ∧
      f.indices 185150=d ∧ f.indices 186203=p ∧ f.indices (gramResultPort (!side))=s.indices (gramResultPort (!side)) ∧
      (∀ x,x<s.indices 31 →f.memory x=s.memory x) ∧
      (∀ i:ℕ, 186000 ≤ i → i < 186128 → f.indices i=s.indices i ∧ f.registers i=s.registers i):=by
  obtain ⟨u,a,run,ha,cost,old,span,words,N,_,mem,back⟩:=requested_tail_gram side s pc n d p R n2 hd dim count prec live input bound
  obtain ⟨other,cut,_,precA,_,_,upper⟩:=requested_gram_preserves_sources side run
  let c:MachineState:={a with pc:=0}
  obtain ⟨ex,hf,_⟩:=program_correct (publishGramSide side) c rfl
  let f:=NLANaturalIndexCode.run (publishGramSide side) c
  have fm:f.memory=a.memory:=run_memory _ _
  have fr:f.registers=a.registers:=by cases side <;>rfl
  have dest:f.indices (gramResultPort side)=a.indices 186215:=by cases side <;>simp [f,c,publishGramSide,gramResultPort,NLANaturalIndexCode.run,applyAssignment,destination,value]
  have keep(i:ℕ)(ne:i≠gramResultPort side)(ne2:i≠186239):f.indices i=a.indices i:=by
    change (NLANaturalIndexCode.run (publishGramSide side) c).indices i=c.indices i
    apply run_index_outside;intro x hx e
    have no:i∉(publishGramSide side).map destination:=by simp [publishGramSide,destination,ne,ne2]
    exact no (List.mem_map.mpr ⟨x,hx,e.symm⟩)
  have ft:f.indices 31=a.indices 31:=keep _ (by cases side <;>decide) (by decide)
  refine ⟨u+1+2,relocateState (requestedGram side).length f,execute_sequence _ _ _ _ _ _ _ run ha ex,
    halted_sequence _ _ _ hf,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact dest.symm ▸ old
  · constructor
    · change f.indices (gramResultPort side)+_≤f.indices 31;rw [dest,ft];exact span
    · intro i j;change ‖NLAPolynomialDegree.readComplex f.memory (f.indices (gramResultPort side)) _-_‖≤_
      rw [dest,fm];exact words i j
  · exact (keep _ (by cases side <;>decide) (by decide)).trans N
  · exact (keep _ (by cases side <;>decide) (by cases side <;>decide)).trans other
  · exact (keep _ (by cases side <;>decide) (by decide)).trans (cut.trans count)
  · exact (keep _ (by cases side <;>decide) (by decide)).trans (precA.trans prec)
  · exact (keep _ (by cases side <;>decide) (by cases side <;>decide)).trans (upper _ (by cases side <;>decide))
  · intro x hx;exact (congrFun fm x).trans (mem x hx)
  · intro i lo hi;exact ⟨(keep i (by cases side <;>simp [gramResultPort] <;>omega) (by omega)).trans (back i lo hi).1,(congrFun fr i).trans (back i lo hi).2⟩
end NLARootBatch.MomentConstruction
end
