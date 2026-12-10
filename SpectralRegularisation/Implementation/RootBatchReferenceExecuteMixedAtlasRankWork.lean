module

public import SpectralRegularisation.Implementation.RootBatchReferenceGuardedMixedAtlasWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 2300000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence NLANaturalIndexCode
def mixedAtlasRank(side:Bool):=sequenceProgram (program saveAtlasRank)
  (sequenceProgram prepareSpatialRank (sequenceProgram (spatialBranch (occupiedAtlasBlock side)) (program advanceAtlasRank)))
def sweepMixedMoments(side:Bool):=indexedSpatialSweep (mixedAtlasRank side)
theorem execute_mixed_atlas_rank {n d p floor top start T r s B E h:ℕ}{side:Bool}{x:Fin (n-d) → ℂ}{U:Fin (n-d) → Fin r → ℂ}
    {R:ℕ → ℕ → ℂ}{seed feat old a g:MachineState}{bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed}
    (ctx:AtlasInput bk feat old a)(width:a.indices 192104=(T+1)*(n-d)*(r*s))(room:a.indices 192104+(n-d)≤a.indices 192101)(hl:h≤T)(i:Fin (n-d))(current:MixedCellsPrefix (mixedGeometryScene ctx room) a h i.val g):
    let c:=mixedGeometryScene ctx room
    ∃ t f,execute (mixedAtlasRank side) t {g with pc:=0}=some f ∧ Halted (mixedAtlasRank side) f ∧
      t≤c.cost h i.val ∧ f.indices 190345=h ∧ f.indices 190521=i.val+1 ∧ g.indices 31≤f.indices 31 ∧
      (∀z,mixedAtlasKept z → f.indices z=g.indices z) ∧ (∀z,z<a.indices 192100 → f.memory z=g.memory z) ∧
      (∀z,z<g.indices 31 → ¬c.touched h i.val z → f.memory z=g.memory z) ∧ c.hit h i.val f.memory:=by
  intro c
  let g0:MachineState:={g with pc:=0}
  obtain ⟨save,hs,_⟩:=program_correct saveAtlasRank g0 rfl
  let b:MachineState:={run saveAtlasRank g0 with pc:=0}
  obtain ⟨sh,sj,si⟩:=save_atlas_rank g0
  have bI(z:ℕ)(safe:z∉[192550,192551,192552]):b.indices z=g.indices z:=si z safe
  have bM:b.memory=g.memory:=run_memory saveAtlasRank g0
  have bGrow:a.indices 31≤b.indices 31:=by rw [bI 31 (by decide)];exact current.grows
  have bIx(z:ℕ)(keep:mixedAtlasKept z):b.indices z=a.indices z:=(bI z (by
    have ex:=keep.1.2.2.2;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ex ⊢;exact ⟨ex.1,ex.2.1,ex.2.2.1⟩)).trans (current.ix z keep)
  have bMem(z:ℕ)(low:z<a.indices 192100):b.memory z=a.memory z:=(congrFun bM z).trans (current.frozen z low)
  have ord:b.indices 190345=h:=(bI _ (by decide)).trans current.height
  have pos:b.indices 190521=i.val:=(bI _ (by decide)).trans current.rank
  have scene:=(ctx.recover bGrow bIx bMem).space
  obtain ⟨t,e,test,he,fee,mem,flag,bit,zero,ei,er⟩:=coarse_rank_test x i b rfl scene hl ord pos
  let e0:MachineState:={e with pc:=0}
  have eI(z:ℕ)(safe:z∉rankIndexChanges):e0.indices z=b.indices z:=ei z safe
  have eM:e0.memory=b.memory:=mem
  have eGrow:a.indices 31≤e0.indices 31:=by rw [eI 31 (by decide)];exact bGrow
  have eIx(z:ℕ)(keep:mixedAtlasKept z):e0.indices z=a.indices z:=(eI z keep.1.2.2.1).trans (bIx z keep)
  have eMem(z:ℕ)(low:z<a.indices 192100):e0.memory z=a.memory z:=(congrFun eM z).trans (bMem z low)
  obtain ⟨u,bf,perform,hf,ucost,grow,ix,low,elsewhere,full⟩:=guarded_mixed_atlas ctx eGrow eIx eMem width room rfl (by omega) i
    ((eI 190345 (by decide)).trans ord) ((eI 190521 (by decide)).trans pos)
    ((eI 190522 (by decide)).trans ((bI 190522 (by decide)).trans current.dimension)) flag bit zero
  let f0:MachineState:={bf with pc:=0}
  obtain ⟨bump,hj,_⟩:=program_correct advanceAtlasRank f0 rfl
  obtain ⟨lh,jj,fi⟩:=advance_atlas_rank f0
  have ends:=execute_sequence _ _ _ _ _ _ _ perform hf bump
  have endsH:=halted_sequence (spatialBranch (occupiedAtlasBlock side)) (program advanceAtlasRank) _ hj
  have middle:=execute_sequence _ _ _ _ _ _ _ test he ends
  have middleH:=halted_sequence prepareSpatialRank (sequenceProgram (spatialBranch (occupiedAtlasBlock side)) (program advanceAtlasRank)) _ endsH
  let out:=relocateState (program saveAtlasRank).length (relocateState prepareSpatialRank.length
    (relocateState (spatialBranch (occupiedAtlasBlock side)).length (run advanceAtlasRank f0)))
  have fm:out.memory=bf.memory:=run_memory advanceAtlasRank f0
  have cap:e0.indices 31=g.indices 31:=(eI 31 (by decide)).trans (bI 31 (by decide))
  refine ⟨_,out,execute_sequence _ _ _ _ _ _ _ save hs middle,halted_sequence _ _ _ middleH,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 3+1+(t+1+(u+1+4))≤(mixedGeometryScene ctx room).cost h i.val
    omega
  · exact lh.trans ((ix 192550 (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans ((eI 192550 (by decide)).trans (sh.trans current.height)))
  · exact jj.trans (congrArg (·+1) ((ix 192551 (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans ((eI 192551 (by decide)).trans (sj.trans current.rank))))
  · change g.indices 31≤(run advanceAtlasRank f0).indices 31;rw [fi 31 (by decide),←cap];exact grow
  · intro z kept;have ex:=kept.1.2.2.2;simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ex
    have adv:z∉[190345,190521,192552]:=by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];exact ⟨ex.2.2.2.1,ex.2.2.2.2.1,ex.2.2.1⟩
    have saveIdx:z∉[192550,192551,192552]:=by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];exact ⟨ex.1,ex.2.1,ex.2.2.1⟩
    exact (fi z adv).trans ((ix z kept.1.1 kept.1.2.1 kept.2).trans ((eI z kept.1.2.2.1).trans (bI z saveIdx)))
  · intro z small;exact (congrFun fm z).trans ((low z small).trans ((congrFun eM z).trans (congrFun bM z)))
  · intro z fit outside;exact (congrFun fm z).trans ((elsewhere z (cap.symm ▸ fit) outside).trans ((congrFun eM z).trans (congrFun bM z)))
  · rw [fm];exact full
end NLARootBatch.MomentGeometry
end
