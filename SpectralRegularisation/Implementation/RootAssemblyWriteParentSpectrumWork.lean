module


public import SpectralRegularisation.Implementation.RootAssemblyAppendChildSpectrumWork
public import SpectralRegularisation.Implementation.RootAssemblyPackedEigenLabelsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblySpectrumWrite
open DeterministicSpectralRegularisation NLARootAssemblyGridCompact NLABalancedRecoveryStageSequence NLARootAssemblyPrivateReturn

def writeSpectrum:=sequenceProgram retain appendChild

theorem write_spectrum (s:MachineState)
    (nodes:s.indices 120004+2*s.indices 150082≤base (s.indices 150082) (s.indices 114013) (s.indices 150100))
    (scores:s.indices 114011+2*s.indices 150082≤base (s.indices 150082) (s.indices 114013) (s.indices 150100))
    (size:(kept (configured s) ((configured s).indices 0)).length+s.indices 114013=s.indices 150082) :
    let n:=s.indices 150082
    let d:=s.indices 114013
    let a:=base n d (s.indices 150100)
    let L:=kept (configured s) ((configured s).indices 0)
    let src:=s.indices 150100+2*(d*d)
    let z:ℂ:=⟨s.registers 8,s.registers 13⟩
    ∃ t f,execute writeSpectrum t {s with pc:=0}=some f ∧ Halted writeSpectrum f ∧ t≤15*n+14*d+49 ∧
      (∀ j:Fin L.length,readComplex f.memory a j.val=old (configured s) (L.get j)) ∧
      (∀ j:Fin d,readComplex f.memory a (L.length+j.val)=2*readComplex s.memory src j.val+z) ∧
      (∀ i,i < a ∨ a+2*n≤ i → f.memory i=s.memory i) ∧ (∀ j,111≤j → f.indices j=s.indices j) ∧
      f.registers 8=s.registers 8 ∧ f.registers 13=s.registers 13:=by
  intro n d a L src z
  have dim:L.length+d=n:=size
  have memroom:src+2*d≤a:=by dsimp [src,a,base,words];omega
  obtain ⟨t,p,ep,hp,ct,ptr,pi,rr,ii,pack⟩:=retain_run s nodes scores
  have dd:p.indices 114013=d:=pi _ (by decide)
  have nn:p.indices 150082=n:=pi _ (by decide)
  have baseEq:p.indices 150100=s.indices 150100:=pi _ (by decide)
  have room:p.indices 150100+2*(p.indices 114013*p.indices 114013)+2*p.indices 114013≤p.indices 63:=by
    rw [baseEq,dd,ptr];exact memroom
  obtain ⟨f,ef,hf,child,frame,idx,re,im⟩:=append_child p room
  have combined:=execute_sequence retain appendChild {s with pc:=0} p f _ _ ep hp ef
  refine ⟨_,_,combined,halted_sequence _ _ _ hf,?_,?_,?_,?_,fun j hj=>(idx j hj).trans (pi j hj),re.trans rr,im.trans ii⟩
  · rw [dd];change t≤15*n+33 at ct;omega
  · intro j
    have read (k:ℕ) (hk:k<2):f.memory (a+2*j.val+k)=p.memory (a+2*j.val+k):=by
      apply frame;left;rw [ptr,nn,dd];change a+2*j.val+k<a+2*(n-d);have sj:=j.isLt;omega
    change readComplex f.memory a j.val=old (configured s) (L.get j)
    have same:readComplex f.memory a j.val=readComplex p.memory a j.val:=congrArg₂ Complex.mk (by simpa using read 0 (by decide)) (read 1 (by decide))
    exact same.trans (pack.data j j.isLt)
  · intro j
    have restoreSrc (k:ℕ) (hk:k<2):p.memory (src+2*j.val+k)=s.memory (src+2*j.val+k):=by
      apply pack.frame;left;change src+2*j.val+k<a;have sj:=j.isLt;omega
    have restoredValue:readComplex p.memory src j.val=readComplex s.memory src j.val:=
      congrArg₂ Complex.mk (by simpa using restoreSrc 0 (by decide)) (restoreSrc 1 (by decide))
    have value:=child ⟨j.val,by rw [dd];exact j.isLt⟩
    have count:p.indices 150082-p.indices 114013=L.length:=by rw [nn,dd];omega
    change readComplex f.memory (p.indices 63) (p.indices 150082-p.indices 114013+j.val)=
      2*readComplex p.memory (p.indices 150100+2*(p.indices 114013*p.indices 114013)) j.val+Complex.mk (p.registers 90) (p.registers 91) at value
    rw [count,ptr,baseEq,dd,rr,ii] at value
    exact value.trans (congrArg (fun w:ℂ=>2*w+z) restoredValue)
  · intro i hi
    have safe:i < p.indices 63+2*(p.indices 150082-p.indices 114013) ∨ p.indices 63+2*((p.indices 150082-p.indices 114013)+p.indices 114013)≤ i:=by
      rw [ptr,nn,dd];change i < a+2*(n-d) ∨ a+2*((n-d)+d)≤ i;omega
    exact (frame i safe).trans (pack.frame i (by change i < a ∨ a+2*L.length≤ i;omega))

end NLARootAssemblySpectrumWrite
end
