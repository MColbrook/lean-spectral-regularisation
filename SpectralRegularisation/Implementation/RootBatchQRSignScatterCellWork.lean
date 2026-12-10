module

public import SpectralRegularisation.Implementation.RootBatchQRSignOriginalLabelWork
public import SpectralRegularisation.Implementation.RootBatchQRSignScatterWordWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def signScatterCell := sequenceProgram decodeSignOriginal signScatterWord

theorem sign_scatter_cell (a : MachineState) (pc : a.pc=0) (label : ℕ)
    (word : a.memory (signOriginalAddress a)=(label:ℝ)) :
    ∃ t f,execute signScatterCell t a=some f ∧ Halted signScatterCell f ∧ t≤28+11*Nat.clog 2 (label+1) ∧
      f.memory (a.indices 179013+2*label)=a.memory (signRealSrc a) ∧
      f.memory (a.indices 179013+2*label+1)=a.memory (signImagSrc a) ∧
      (∀ x,x≠a.indices 179013+2*label → x≠a.indices 179013+2*label+1 → f.memory x=a.memory x) ∧
      (∀ k,5≤k → (k<179020 ∨ 179023<k) → f.indices k=a.indices k) ∧
      ∀ k,4≤k → (k<179020 ∨ 179021<k) → f.registers k=a.registers k:=by
  obtain ⟨u,g,go,hg,ut,ix,mem,hi,hr⟩:=decode_sign_original a pc label word
  let c:={g with pc:=0}
  obtain ⟨run,stop⟩:=sign_scatter_word c rfl
  obtain ⟨r,i,frame,high⟩:=sign_scatter_written c
  have addr : signScatterAddress c=a.indices 179013+2*label:=by
    unfold signScatterAddress;change g.indices 179013+(g.indices 1+g.indices 1)=_
    rw [hi _ (by decide) (by decide) (by decide),ix];omega
  have src : signRealSrc c=signRealSrc a:=by
    unfold signRealSrc;change g.indices 179009+g.indices 179011=_
    rw [hi _ (by decide) (by decide) (by decide),hi _ (by decide) (by decide) (by decide)]
  have ims : signImagSrc c=signImagSrc a:=by unfold signImagSrc;rw [src,show c.indices 179001=a.indices 179001 from hi _ (by decide) (by decide) (by decide)]
  rw [addr] at r i frame
  have cm : c.memory=a.memory:=mem
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hg run,halted_sequence _ _ _ stop,by omega,?_,?_,?_,?_,?_⟩
  · simpa only [relocateState,src,cm] using r
  · simpa only [relocateState,ims,cm] using i
  · intro x hx hy;exact (frame x hx hy).trans (congrFun cm x)
  · intro k hk out;exact (high k out).trans (hi k hk (by omega) (by omega))
  · intro k hk out
    change (signScatterWritten c).registers k=_
    simp only [signScatterWritten,Function.update_of_ne (show k≠179020 by omega),Function.update_of_ne (show k≠179021 by omega)]
    exact hr k hk
end NLARootBatch.Packed
end
