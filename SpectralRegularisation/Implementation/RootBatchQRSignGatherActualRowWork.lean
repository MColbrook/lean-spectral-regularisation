module

public import SpectralRegularisation.Implementation.RootBatchQRSignOriginalGatherWork
public import SpectralRegularisation.Implementation.RootBatchQRSignScatterProgressWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARealRegisterFrames

def signGatherSelectedRow (side : Bool):=sequenceProgram decodeSignOriginal (signOriginalGather side)

theorem sign_gather_source_ports (side : Bool) {a f : MachineState} {t : ℕ} (ex : execute (signOriginalGather side) t a=some f):
    f.indices 120002=a.indices 120002 ∧ f.indices 120003=a.indices 120003 ∧ f.indices 31=a.indices 31:=by
  refine ⟨?_,?_,?_⟩ <;> apply execute_keeps_index _ _ _ _ _ _ ex <;> cases side <;> unfold programKeepsIndex <;> decide +kernel

theorem gather_actual_original_row (a : MachineState) (pc : a.pc=0) (side : Bool) (n label : ℕ)
    (dim : a.indices 179000=n) (npos : 0<n) (labelWord : a.memory (signOriginalAddress a)=(label:ℝ))
    (room : a.indices (signOriginalMatrixPort side)+2*(if side then label else label*n)+n*(2*(if side then n else 1))≤signGatherDest a) :
    ∃ t f,execute (signGatherSelectedRow side) t a=some f ∧ Halted (signGatherSelectedRow side) f ∧ t≤28*n+62+11*Nat.clog 2 (label+1) ∧
      (∀ j<n,NLAPolynomialDegree.readComplex f.memory (signGatherDest a) j=
        NLAPolynomialDegree.readComplex a.memory (a.indices (signOriginalMatrixPort side)) (signGatherCoordinate side n label j)) ∧
      (∀ x,x<signGatherDest a ∨ signGatherDest a+2*n≤x → f.memory x=a.memory x) ∧
      (∀ k,179000≤k → (k<179020 ∨ 179021<k) → k≠179040 → k≠179041 → k≠179042 → f.indices k=a.indices k) ∧
      f.indices 120002=a.indices 120002 ∧ f.indices 120003=a.indices 120003 ∧ f.indices 31=a.indices 31:=by
  obtain ⟨u,g,go,hg,ct,lab,mem,idx,re⟩:=decode_sign_original a pc label labelWord
  let c:={g with pc:=0}
  have reg (k : ℕ) (h : 5≤k) (x : k≠179020) (y : k≠179021) : c.indices k=a.indices k:=idx k h x y
  have cd : c.indices 179000=n:=(reg _ (by decide) (by decide) (by decide)).trans dim
  have source : c.indices (signOriginalMatrixPort side)=a.indices (signOriginalMatrixPort side):=by apply reg <;> cases side <;> decide
  have target : signGatherDest c=signGatherDest a:=by
    unfold signGatherDest;rw [reg 179031 (by decide) (by decide) (by decide),reg 179011 (by decide) (by decide) (by decide),reg 179000 (by decide) (by decide) (by decide)]
  have sep : signGatherOrigin c side+n*(2*signGatherStride c side)≤signGatherDest c:=by
    unfold signGatherOrigin signGatherStride;rw [source,show c.indices 1=label from lab,cd,target];exact room
  obtain ⟨v,f,run,hh,vt,w,fr,ii,rr⟩:=sign_original_gather c rfl side n cd npos sep
  obtain ⟨x0,x1,x2⟩:=sign_gather_source_ports side run
  have cm : c.memory=a.memory:=mem
  rw [target,cm,source,show c.indices 1=label from lab] at w
  rw [target,cm] at fr
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hg run,halted_sequence _ _ _ hh,by omega,w,fr,?_,
    x0.trans (reg _ (by decide) (by decide) (by decide)),x1.trans (reg _ (by decide) (by decide) (by decide)),x2.trans (reg _ (by decide) (by decide) (by decide))⟩
  intro k hk out h0 h1 h2;exact (ii k hk h0 h1 h2).trans (reg k (by omega) (by omega) (by omega))
end NLARootBatch.Packed
end
