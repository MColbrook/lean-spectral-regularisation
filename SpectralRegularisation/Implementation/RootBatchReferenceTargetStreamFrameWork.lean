module

public import SpectralRegularisation.Implementation.RootBatchReferenceSavedTaylorStreamsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver
theorem target_taylor_words_frame {r:ℕ} (c:Fin r→ℂ) (z:ℂ) (h:ℕ) (I:GridKey) (col:Fin r) (s:ℕ)
    (a:MachineState) (pc:a.pc=0) (count:a.indices 180012=s) (node:pointAt a=z)
    (center:cellCenterAt a=cellCenter (cellWidth h) I) (width:a.registers 190414=cellWidth h)
    (entry:termAt a=c col) (far:8*cellWidth h<‖z-cellCenter (cellWidth h) I‖):
    ∃ t f,execute targetTaylorWords t a=some f ∧ Halted targetTaylorWords f ∧ t≤14*s+24 ∧
      (∀ j,j<s → NLAPolynomialDegree.readComplex f.memory (a.indices 190405) j=cellCoefficient c z h I col j) ∧
      (∀ y,y<a.indices 190405 ∨ a.indices 190405+2*s≤y → f.memory y=a.memory y) ∧
      (∀ k,k∉termIndexChanges → f.indices k=a.indices k) ∧
      ∀ k,k∉termRealChanges → k∉[190401,190402,190403,190404,190415,190416,190417,190418,190419,190420] → f.registers k=a.registers k:=by
  have nz:pointAt a≠cellCenterAt a:=by
    rw [node,center];intro eq;rw [eq,sub_self,norm_zero] at far
    exact (not_lt_of_ge (mul_nonneg (by norm_num) (cell_width_positive h).le)) far
  obtain ⟨b,prep,hb,ratio,term,idx,mem,rs⟩:=prepare_target_ratio a pc nz
  let e:={b with pc:=0}
  have n:e.indices 180012=s:=(congrFun idx _).trans count
  have dst:e.indices 190405=a.indices 190405:=congrFun idx _
  have start:termAt e=c col/(z-cellCenter (cellWidth h) I):=by rw [←entry,←node,←center];exact term
  have rr:ratioAt e=(cellWidth h:ℂ)/(z-cellCenter (cellWidth h) I):=by rw [←node,←center,←width];exact ratio
  obtain ⟨u,f,write,hf,bound,words,_,frames,ix,fr⟩:=emit_geometric_series s e rfl n
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ prep hb write,halted_sequence _ _ _ hf,?_,?_,?_,?_,?_⟩
  · change 19+1+u≤_;omega
  · intro j fit;have w:=words j fit;rw [dst,start,rr] at w
    exact w.trans (by unfold cellCoefficient;ring)
  · intro y outside;exact (frames y (by rw [dst];exact outside)).trans (congrFun mem y)
  · intro k guard;exact (ix k guard).trans (congrFun idx k)
  · intro k safe free;exact (fr k safe).trans (rs k free)
theorem stream_saved_target_frame {k n:ℕ} (left:Bool) (c:Fin k→ℂ) (z:ℂ) (tgt:Fin n) (col:Fin k)
    (h s:ℕ) (I:GridKey) (a:MachineState) (pc:a.pc=0)
    (pos:a.indices 190453=tgt.val) (index:a.indices 190451=col.val) (dim:a.indices 180000=n)
    (pole:NLAPolynomialDegree.readComplex a.memory (a.indices 113707) tgt.val=z)
    (base:NLAPolynomialDegree.readComplex a.memory (a.indices (savedLowRank left+4)) (col.val*n+tgt.val)=c col)
    (count:a.indices 180012=s) (center:cellCenterAt a=cellCenter (cellWidth h) I) (width:a.registers 190414=cellWidth h)
    (far:8*cellWidth h<‖(if left then star z else z)-cellCenter (cellWidth h) I‖):
    ∃ t f,execute (streamSavedTaylor left true) t a=some f ∧ Halted (streamSavedTaylor left true) f ∧
      t≤14*s+50 ∧ (∀ j,j<s → NLAPolynomialDegree.readComplex f.memory (a.indices 190405) j=
        cellCoefficient c (if left then star z else z) h I col j) ∧
      (∀ y,y<a.indices 190405 ∨ a.indices 190405+2*s≤y → f.memory y=a.memory y) ∧
      (∀ q,q∉[190479,132853,132854,181231,184205,190450,190455,190456,190457,190458] → q∉termIndexChanges → f.indices q=a.indices q) ∧
      ∀ q,q∉termRealChanges → q∉[190401,190402,190403,190404,190410,190411,190415,190416,190417,190418,190419,190420] → f.registers q=a.registers q:=by
  obtain ⟨u,b,load,hb,up,node,term,mem,ix,re⟩:=load_saved_taylor_pair left true a pc
  let e:={b with pc:=0}
  have pt:pointAt e=(if left then star z else z):=by
    change pointAt b=_;cases left <;> simpa [pos,pole] using node
  have cc:termAt e=c col:=by change termAt b=_;simpa [pos,index,dim,base] using term
  have ctr:cellCenterAt e=cellCenter (cellWidth h) I:=by
    rw [←center];apply Complex.ext
    · exact re 190412 (by decide)
    · exact re 190413 (by decide)
  obtain ⟨v,f,ex,hf,vc,words,frame,fi,fr⟩:=target_taylor_words_frame c _ h I col s e rfl
    ((ix 180012 (by decide)).trans count) pt ctr ((re 190414 (by decide)).trans width) cc far
  have addr:e.indices 190405=a.indices 190405:=ix 190405 (by decide)
  rw [addr] at words frame
  exact ⟨_,_,execute_sequence _ _ _ _ _ _ _ load hb ex,halted_sequence _ _ _ hf,by omega,words,
    fun y ok=>(frame y ok).trans (congrFun mem y),fun q guards safe=>(fi q safe).trans (ix q guards),
    by intro q safe guards;simp at guards;exact (fr q safe (by simp;tauto)).trans (re q (by simp;tauto))⟩
end NLARootBatch.MomentGeometry
end
