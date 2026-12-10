module

public import SpectralRegularisation.Implementation.RootBatchReferenceSavedTaylorStreamsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSavedTaylorPairWork
public import SpectralRegularisation.Implementation.RootBatchReferenceTaylorStreamsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
theorem stream_saved_source_frame {d k:ℕ} (left:Bool) (x:Fin d→ℂ) (U:Fin d→Fin k→ℂ) (i:Fin d) (col:Fin k)
    (h s:ℕ) (I:GridKey) (a:MachineState) (pc:a.pc=0)
    (pos:a.indices 190452=i.val) (index:a.indices 190451=col.val) (rank:a.indices (savedLowRank left)=k)
    (pole:NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank left+3)) i.val=x i)
    (base:NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank left+1)) (i.val*k+col.val)=U i col)
    (count:a.indices 180012=s) (belongs:sourceKey (cellWidth h) (x i)=I)
    (center:cellCenterAt a=cellCenter (cellWidth h) I) (width:a.registers 190414=cellWidth h):
    ∃ t f,execute (streamSavedTaylor left false) t a=some f ∧ Halted (streamSavedTaylor left false) f ∧
      t≤14*s+35 ∧ (∀ j,j<s → NLAPolynomialDegree.readComplex f.memory (a.indices 190405) j=cellFeature x U h I col j i) ∧
      (∀ z,z<a.indices 190405 ∨ a.indices 190405+2*s≤z → f.memory z=a.memory z) ∧
      (∀ k,k∉[190479,132853,132854,181231,184205,190450,190455,190456,190457,190458] → k∉termIndexChanges → f.indices k=a.indices k) ∧
      ∀ k,k∉[190401,190402,190410,190411,190419,190403,190404] → k∉termRealChanges → f.registers k=a.registers k:=by
  obtain ⟨u,b,load,hb,up,node,term,mem,ix,re⟩:=load_saved_taylor_pair left false a pc
  let e:={b with pc:=0}
  have pt:pointAt e=x i:=by change pointAt b=_;simpa [pos,pole] using node
  have cc:termAt e=U i col:=by change termAt b=_;simpa [pos,index,rank,base] using term
  have ctr:cellCenterAt e=cellCenter (cellWidth h) I:=by
    rw [←center];apply Complex.ext
    · exact re 190412 (by decide)
    · exact re 190413 (by decide)
  obtain ⟨v,f,ex,hf,vc,words,frame,fi,fr⟩:=source_taylor_words x U h I i col s e rfl
    ((ix 180012 (by decide)).trans count) belongs pt ctr ((re 190414 (by decide)).trans width) cc
  have addr:e.indices 190405=a.indices 190405:=ix 190405 (by decide)
  rw [addr] at words frame
  exact ⟨_,_,execute_sequence _ _ _ _ _ _ _ load hb ex,halted_sequence _ _ _ hf,by omega,words,
    fun z ok=>(frame z ok).trans (congrFun mem z),fun k q r=>(fi k r).trans (ix k q),
    by intro k q r;simp at q;exact (fr k r (by tauto) (by tauto)).trans (re k (by simp;tauto))⟩
end NLARootBatch.MomentGeometry
end
