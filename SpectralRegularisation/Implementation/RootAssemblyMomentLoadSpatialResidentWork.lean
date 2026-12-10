module

public import SpectralRegularisation.Implementation.RootAssemblyMomentSavedSpatialCellWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialDirectoryFetchWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialPrecisionReloadWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1950000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Packed

def loadSpatialResident (side:Bool):=sequenceProgram (fetchGramRecord side) reloadSpatialPrecision

theorem load_spatial_resident (side:Bool)(a:MachineState)(pc:a.pc=0)
    {floor N b rows cols rlist clist inv:ℕ}{cp bp:Bool→ℕ}{M:Bool→ℕ→ℕ→ℝ}
    (saved:SavedGramCell (recordOf side a) floor (a.indices 31) N b rows cols rlist clist inv cp bp M a.memory)
    (bits:a.indices 187463=b)(mesh:a.registers 187464=groupMesh b)(shift:a.registers 187465=(groupMantissa b:ℝ))
    (radix:a.registers 187466=((2^(26*b):ℕ):ℝ)):
    let q:=savedGramNumber rlist rows clist cols inv cp bp
    ∃t f,execute (loadSpatialResident side) t a=some f ∧ Halted (loadSpatialResident side) f ∧
      t≤(liveCellFields.map (fieldClock q)).sum+19 ∧ ResidentR f N b rows cols M ∧
      f.indices 190480=rlist ∧ f.indices 190482=clist ∧ f.indices 191000=inv ∧
      f.memory=a.memory ∧ f.indices 31=a.indices 31 ∧
      (∀ i,178000≤ i → i∉[190480,190482,191000,190527,190528,190529] → f.indices i=a.indices i) ∧
      (∀ i,178000≤ i → f.registers i=a.registers i):=by
  intro q
  obtain ⟨u,g,load,hl,time,words,place,mem,top,ix,rr⟩:=fetch_gram_record side a pc q saved.fields
  let g0:MachineState:={g with pc:=0}
  obtain ⟨f,restore,hf,bit,m,h,r,ram,fi,fr⟩:=reload_spatial_precision g0 rfl
  let out:=relocateState (fetchGramRecord side).length f
  have numbers(x:ℕ×ℕ)(hx:x∈liveCellFields):out.indices x.2=q x.1:=by
    have excludes:∀x∈liveCellFields,x.2≠190529 ∧ x.2≠132702:=by decide +kernel
    exact (fi _ (excludes x hx).1 (excludes x hx).2).trans (words x hx)
  have oi:out.indices 31=a.indices 31:=(fi _ (by decide) (by decide)).trans top
  have om:out.memory=a.memory:=ram.trans mem
  have colsEq(p:Bool):out.indices (nextColumn p)=cp p:=by
    cases p
    · exact numbers (4,132811) (by decide)
    · exact numbers (5,132812) (by decide)
  have biasEq(p:Bool):out.indices (nextBias p)=bp p:=by
    cases p
    · exact numbers (6,132813) (by decide)
    · exact numbers (7,132814) (by decide)
  have b0:g0.indices 187463=b:=(ix 187463 (by decide) (by decide) (by decide)).trans bits
  have real (i:ℕ)(lo:178000≤ i):g0.registers i=a.registers i:=rr i (by omega) (by omega)
  refine ⟨_,out,execute_sequence _ _ _ _ _ _ _ load hl restore,halted_sequence _ _ _ hf,?_,
    ⟨numbers (3,132701) (by decide),numbers (1,132810) (by decide),bit.trans (congrArg (26*·) b0),
      m.trans ((real _ (by decide)).trans mesh),h.trans ((real _ (by decide)).trans shift),
      r.trans ((real _ (by decide)).trans radix),(fr _ (by decide)).trans (place.trans saved.place),
      saved.order,saved.width,saved.precision,saved.bounds,?_,?_,?_⟩,
    numbers (0,190480) (by decide),numbers (2,190482) (by decide),numbers (11,191000) (by decide),om,oi,?_,?_⟩
  · change u+1+6≤_;omega
  · intro p;rw [colsEq,oi];exact saved.colEnd p
  · intro p;rw [biasEq,oi];exact saved.biasEnd p
  · intro p;rw [colsEq,biasEq,om];exact saved.data p
  · intro i hi no;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at no
    apply (fi _ (by omega) (by omega)).trans
    apply ix _ (by omega) _ (by simp;omega)
    simp [liveCellFields];omega
  · intro i hi;exact (fr _ (by simp;omega)).trans (real i hi)
end NLARootBatch.MomentConstruction
end
