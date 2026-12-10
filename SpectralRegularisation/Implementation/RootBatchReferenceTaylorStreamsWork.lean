module

public import SpectralRegularisation.Implementation.RootBatchReferencePhysicalTaylorRatiosWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver
def sourceTaylorWords:=sequenceProgram prepareSourceRatio (countedGroups emitGeometricTerm)
def targetTaylorWords:=sequenceProgram prepareTargetRatio (countedGroups emitGeometricTerm)

theorem source_taylor_words {d r:ℕ} (x:Fin d→ℂ) (U:Fin d→Fin r→ℂ) (h:ℕ) (I:GridKey)
    (i:Fin d) (col:Fin r) (s:ℕ) (a:MachineState) (pc:a.pc=0)
    (count:a.indices 180012=s) (belongs:sourceKey (cellWidth h) (x i)=I)
    (node:pointAt a=x i) (center:cellCenterAt a=cellCenter (cellWidth h) I)
    (width:a.registers 190414=cellWidth h) (entry:termAt a=U i col):
    ∃ t f,execute sourceTaylorWords t a=some f ∧ Halted sourceTaylorWords f ∧ t≤14*s+9 ∧
      (∀ j,j<s → NLAPolynomialDegree.readComplex f.memory (a.indices 190405) j=cellFeature x U h I col j i) ∧
      (∀ z,z<a.indices 190405 ∨ a.indices 190405+2*s≤z → f.memory z=a.memory z) ∧
      (∀ k,k∉termIndexChanges → f.indices k=a.indices k) ∧
      ∀ k,k∉termRealChanges → k≠190403 → k≠190404 → f.registers k=a.registers k:=by
  have nz:a.registers 190414≠0:=by rw [width];exact (cell_width_positive h).ne'
  obtain ⟨b,prep,hb,ratio,term,idx,mem,keep⟩:=prepare_source_ratio a pc nz
  let e:={b with pc:=0}
  have n:e.indices 180012=s:=(congrFun idx _).trans count
  have dst:e.indices 190405=a.indices 190405:=congrFun idx _
  have start:termAt e=U i col:=term.trans entry
  have rr:ratioAt e=(x i-cellCenter (cellWidth h) I)/(cellWidth h:ℂ):=by rw [←node,←center,←width];exact ratio
  obtain ⟨u,f,write,hf,bound,words,_,frames,ix,rx⟩:=emit_geometric_series s e rfl n
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ prep hb write,halted_sequence _ _ _ hf,?_,?_,?_,?_,?_⟩
  · change 4+1+u≤_;omega
  · intro j fit;have r:=words j fit;rw [dst,start,rr] at r
    change NLAPolynomialDegree.readComplex f.memory (a.indices 190405) j=cellFeature x U h I col j i
    simpa [cellFeature,belongs] using r
  · intro z outside;exact (frames z (by rw [dst];exact outside)).trans (congrFun mem z)
  · intro k guard;exact (ix k guard).trans (congrFun idx k)
  · intro k guard k1 k2;exact (rx k guard).trans (keep k k1 k2)

theorem target_taylor_words {r:ℕ} (c:Fin r→ℂ) (z:ℂ) (h:ℕ) (I:GridKey) (col:Fin r) (s:ℕ)
    (a:MachineState) (pc:a.pc=0) (count:a.indices 180012=s) (node:pointAt a=z)
    (center:cellCenterAt a=cellCenter (cellWidth h) I) (width:a.registers 190414=cellWidth h)
    (entry:termAt a=c col) (far:8*cellWidth h<‖z-cellCenter (cellWidth h) I‖):
    ∃ t f,execute targetTaylorWords t a=some f ∧ Halted targetTaylorWords f ∧ t≤14*s+24 ∧
      (∀ j,j<s → NLAPolynomialDegree.readComplex f.memory (a.indices 190405) j=cellCoefficient c z h I col j) ∧
      (∀ y,y<a.indices 190405 ∨ a.indices 190405+2*s≤y → f.memory y=a.memory y) ∧
      ∀ k,k∉termIndexChanges → f.indices k=a.indices k:=by
  have nz:pointAt a≠cellCenterAt a:=by
    rw [node,center];intro eq;rw [eq,sub_self,norm_zero] at far
    exact (not_lt_of_ge (mul_nonneg (by norm_num) (cell_width_positive h).le)) far
  obtain ⟨b,prep,hb,ratio,term,idx,mem,_⟩:=prepare_target_ratio a pc nz
  let e:={b with pc:=0}
  have n:e.indices 180012=s:=(congrFun idx _).trans count
  have dst:e.indices 190405=a.indices 190405:=congrFun idx _
  have start:termAt e=c col/(z-cellCenter (cellWidth h) I):=by rw [←entry,←node,←center];exact term
  have rr:ratioAt e=(cellWidth h:ℂ)/(z-cellCenter (cellWidth h) I):=by rw [←node,←center,←width];exact ratio
  obtain ⟨u,f,write,hf,bound,words,_,frames,ix,_⟩:=emit_geometric_series s e rfl n
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ prep hb write,halted_sequence _ _ _ hf,?_,?_,?_,?_⟩
  · change 19+1+u≤_;omega
  · intro j fit;have w:=words j fit;rw [dst,start,rr] at w
    exact w.trans (by unfold cellCoefficient;ring)
  · intro y outside;exact (frames y (by rw [dst];exact outside)).trans (congrFun mem y)
  · intro k guard;exact (ix k guard).trans (congrFun idx k)
end NLARootBatch.MomentGeometry
end
