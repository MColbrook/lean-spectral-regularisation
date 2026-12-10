module

public import SpectralRegularisation.Implementation.RootBatchReferenceClassifyRepresentativeWork
public import SpectralRegularisation.Implementation.RootBatchReferenceParentRadixWork
public import SpectralRegularisation.Implementation.RootBatchReferenceTestRepresentativeWork
public import SpectralRegularisation.Implementation.RootBatchReferenceMarkLocalCellWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def classifyIndexKept (k:ℕ):Prop:=k≠190310 ∧ (k<190513 ∨ 190517<k) ∧ k∉[190532,190534,190535]
def classifyRealKept (k:ℕ):Prop:=(k<190310 ∨ 190319<k) ∧ k∉[190412,190413,190414,190442,190440,190441,190530,190531,190533,190368]
instance (k:ℕ):Decidable (classifyIndexKept k):=by unfold classifyIndexKept;infer_instance
instance (k:ℕ):Decidable (classifyRealKept k):=by unfold classifyRealKept;infer_instance

theorem classify_representative_frame {n T h:ℕ} (x:Fin n→ℂ) (i:Fin n) (z:ℂ)
    (a:MachineState) (pc:a.pc=0) (depth:a.indices 190302=T) (level:a.indices 190345=h)
    (ord:a.indices 185241=i.val) (fit:h≤T) (path:PathWords x T (a.indices 190340) a.memory i)
    (radix:a.registers 190368=(2:ℝ)^h) (point:pointAt a=z):
    ∃ t f,execute classifyRepresentative t a=some f ∧ Halted classifyRepresentative f ∧ t≤101 ∧
      (f.indices 190535=1 ↔ sourceKey (cellWidth h) (x i)∈acceptedKeys x z T h) ∧
      (f.indices 190535=0 ∨ f.indices 190535=1) ∧ f.memory=a.memory ∧ f.registers 190368=(2:ℝ)^h ∧
      (∀ k,classifyIndexKept k → f.indices k=a.indices k) ∧
      ∀ k,classifyRealKept k → f.registers k=a.registers k:=by
  obtain ⟨u,b,first,hb,up,half,full,bm,bi,br⟩:=set_parent_radix h a pc level radix
  let c:={b with pc:=0}
  have cm:c.memory=a.memory:=bm
  have path1:PathWords x T (c.indices 190340) c.memory i:=by rw [cm,show c.indices 190340=a.indices 190340 from bi 190340 (by decide)];exact path
  have pt1:pointAt c=z:=by rw [←point];apply Complex.ext <;> first | exact br 190410 (by decide) | exact br 190411 (by decide)
  obtain ⟨g,pt,hg,pflag,gm,gi,gr⟩:=test_representative x true i z c rfl
    ((bi 190302 (by decide)).trans depth) ((bi 190345 (by decide)).trans level) ((bi 185241 (by decide)).trans ord)
    fit path1 half pt1
  let c':={g with pc:=0}
  obtain ⟨v,save,hv,ps,rs,vm,vi,vr⟩:=save_parent_flag c' rfl
  let e:={v with pc:=0}
  have em:e.memory=a.memory:=vm.trans (gm.trans bm)
  have ei(k:ℕ)(lo:k≠190310)(outside:k<190513 ∨ 190517<k)(q:k≠190534)(r:k≠190532):e.indices k=a.indices k:=
    (vi k q r).trans ((gi k lo outside).trans (bi k r))
  have ere(k:ℕ)(u:k<190310 ∨ 190319<k)(v:k∉[190412,190413,190414,190442,190440,190441])
      (p:k≠190530)(q:k≠190368)(b:k∉[190530,190531,190533,190368]):e.registers k=a.registers k:=
    (vr k p q).trans ((gr k u v).trans (br k b))
  have path2:PathWords x T (e.indices 190340) e.memory i:=by
    rw [em,ei 190340 (by decide) (by decide) (by decide) (by decide)];exact path
  have pt2:pointAt e=z:=by rw [←point];apply Complex.ext <;> first | exact ere 190410 (by decide) (by decide) (by decide) (by decide) (by decide) | exact ere 190411 (by decide) (by decide) (by decide) (by decide) (by decide)
  have R:e.registers 190368=(2:ℝ)^h:=rs.trans ((gr 190531 (by decide) (by decide)).trans full)
  have D:e.indices 190302=T:=(ei 190302 (by decide) (by decide) (by decide) (by decide)).trans depth
  have L:e.indices 190345=h:=(ei 190345 (by decide) (by decide) (by decide) (by decide)).trans level
  have J:e.indices 185241=i.val:=(ei 185241 (by decide) (by decide) (by decide) (by decide)).trans ord
  obtain ⟨f,ct,hf,cflag,fm,fi,fr⟩:=test_representative x false i z e rfl D L J fit path2 R pt2
  let endState:={f with pc:=0}
  obtain ⟨w,k,done,hk,wp,accept,binary,km,kr,ki⟩:=mark_local_cell x i z h T endState rfl
    ((fi 190345 (by decide) (by decide)).trans L) fit cflag
    ((fi 190534 (by decide) (by decide)).trans (ps.trans pflag))
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ first hb (execute_sequence _ _ _ _ _ _ _ pt hg
    (execute_sequence _ _ _ _ _ _ _ save hv (execute_sequence _ _ _ _ _ _ _ ct hf done))),
    halted_sequence _ _ _ (halted_sequence _ _ _ (halted_sequence _ _ _ (halted_sequence _ _ _ hk))),
    ?_,accept,binary,km.trans (fm.trans em),(congrFun kr 190368).trans ((fr 190368 (by decide) (by decide)).trans R),?_,?_⟩
  · change u+1+(41+1+(4+1+(41+1+w)))≤_;omega
  · intro j safe
    obtain ⟨special,out,neq⟩:=safe;simp at neq
    exact (ki j (by tauto) (by tauto)).trans ((fi j special out).trans (ei j special out (by tauto) (by tauto)))
  · intro j safe
    obtain ⟨out,neq⟩:=safe;simp at neq
    exact (congrFun kr j).trans ((fr j out (by simp;tauto)).trans
      (ere j out (by simp;tauto) (by tauto) (by tauto) (by simp;tauto)))
end NLARootBatch.MomentGeometry
end
