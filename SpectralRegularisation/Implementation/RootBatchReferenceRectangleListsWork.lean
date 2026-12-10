module

public import SpectralRegularisation.Implementation.RootBatchReferenceRectangleListPortsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceGatherWindowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def makeCellLists:=sequenceProgram (program rowsAtFront) (sequenceProgram (gatherWindow 40)
  (sequenceProgram (program colsAtFront) (sequenceProgram (appendWindowOffset 0 (0,0)) (program finalWindowCounts))))
structure RectangleLists {n:ℕ} (x:Fin n→ℂ) (h:ℕ) (I:GridKey) (s:MachineState) where
  rows:List (Fin n)
  cols:List (Fin n)
  rowCount:s.indices 190481=rows.length
  colCount:s.indices 190483=cols.length
  rowWords:StoredOrdinals rows (s.indices 190480) s.memory
  colWords:StoredOrdinals cols (s.indices 190482) s.memory
  rowUnique:rows.Nodup
  colUnique:cols.Nodup
  rowKeys:∀ i:Fin n,i∈rows ↔ sourceKey (cellWidth h) (x i)∈neighbors 40 I
  colKeys:∀ i:Fin n,i∈cols ↔ sourceKey (cellWidth h) (x i)=I
  rankSlice:∃ u,CellSlice x h I (s.indices 190521) u (s.indices 190482) s.memory
  adjacency:s.indices 190480+rows.length=s.indices 190482
  live:s.indices 190482+cols.length=s.indices 31

theorem make_cell_lists {n:ℕ} (x:Fin n→ℂ) (h start:ℕ) (I:GridKey) (a:MachineState) (pc:a.pc=0)
    (rad:∀ i,‖x i‖≤2) (ready:WindowReady x h start I a):
    ∃ (t:ℕ) (f:MachineState) (data:RectangleLists x h I f),execute makeCellLists t a=some f ∧ Halted makeCellLists f ∧
      t≤6562*(16*Nat.clog 2 (n+1)+66)+11*(data.rows.length+data.cols.length)+12 ∧
      f.indices 190480=a.indices 31 ∧ (∀ k,k<a.indices 31 → f.memory k=a.memory k) ∧
      (∀ k,windowIndexKept k → k∉windowBookFields → f.indices k=a.indices k) ∧
      ∀ k,windowRealKept k → f.registers k=a.registers k:=by
  obtain ⟨e0,h0,_⟩:=program_correct rowsAtFront a pc
  let b:={run rowsAtFront a with pc:=0}
  obtain ⟨rb,bi⟩:=rows_at_front a
  have b31:b.indices 31=a.indices 31:=bi 31 (by decide)
  have brd:WindowReady x h start I b:=ready.copy (fun k mem=>bi k (by simp at mem ⊢;omega))
    (run_reals _ _) (run_memory _ _) b31.ge
  obtain ⟨u,g,rs,gr,hg,cu,g31,rnd,rkeys,rwords,grd,gm,gi,grs⟩:=gather_window x h start 40 I b rfl rad brd
  let e:={g with pc:=0}
  obtain ⟨e2,h2,_⟩:=program_correct colsAtFront e rfl
  let c:={run colsAtFront e with pc:=0}
  obtain ⟨cb,cr,ci⟩:=cols_at_front e
  have eb:e.indices 31=a.indices 31+rs.length:=g31.trans (by rw [b31])
  have er:e.indices 190480=a.indices 31:=(gi 190480 (by decide)).trans rb
  have c31:c.indices 31=e.indices 31:=ci 31 (by decide)
  have cbase:c.indices 190482=a.indices 31+rs.length:=cb.trans eb
  have crs:c.indices 190481=rs.length:=by change (run colsAtFront e).indices 190481=_;rw [cr,eb,er];omega
  have refer:WindowReady x h start I e:=grd.at_pc 0
  have crd:WindowReady x h start I c:=refer.copy (fun k mem=>ci k (by simp at mem ⊢;omega))
    (run_reals _ _) (run_memory _ _) c31.ge
  obtain ⟨v,g',l,w,cell,hs,vc,front,slice,_,lo,_,g'm,g'i,g're⟩:=append_window_offset_located x h start 0 I (0,0) c rfl rad crd
  have centered:offsetCell 0 I (0,0)=I:=by simp [offsetCell]
  rw [centered] at slice
  obtain ⟨cs,clen,cnd,ckeys,cwords⟩:=slice.word_list
  rw [←clen] at vc front
  let f':={g' with pc:=0}
  obtain ⟨last,hl,_⟩:=program_correct finalWindowCounts f' rfl
  let f:=run finalWindowCounts f'
  obtain ⟨count,first,fi⟩:=final_window_counts f'
  have cfront:c.indices 31=a.indices 31+rs.length:=c31.trans eb
  have fbase:f.indices 190482=a.indices 31+rs.length:=(fi 190482 (by decide)).trans ((g'i 190482 (by decide)).trans cbase)
  have frows:f.indices 190481=rs.length:=(fi 190481 (by decide)).trans ((g'i 190481 (by decide)).trans crs)
  have fcols:f.indices 190483=cs.length:=by
    change (run finalWindowCounts f').indices 190483=_;rw [count]
    change g'.indices 31-g'.indices 190482=_
    rw [front,g'i 190482 (by decide),cbase,cfront];omega
  have f31:f.indices 31=a.indices 31+rs.length+cs.length:=by
    change (run finalWindowCounts f').indices 31=_;rw [fi 31 (by decide)]
    change g'.indices 31=_;rw [front,cfront]
  have frowptr:f.indices 190480=a.indices 31:=(fi 190480 (by decide)).trans ((g'i 190480 (by decide)).trans ((ci 190480 (by decide)).trans er))
  have fm:f.memory=g'.memory:=run_memory _ _
  have orig(z:ℕ)(hz:z<c.indices 31):f.memory z=g.memory z:=(congrFun fm _).trans ((g'm z (Or.inl hz)).trans (congrFun (run_memory colsAtFront e) z))
  have rwds:StoredOrdinals rs (f.indices 190480) f.memory:=by
    rw [frowptr];rw [b31] at rwords
    apply rwords.transport
    intro z lo hi;exact orig z (by rw [cfront];exact hi)
  have cwds:StoredOrdinals cs (f.indices 190482) f.memory:=by rw [fbase,←cfront,fm];exact cwords
  have rank:f.indices 190521=l:=first.trans lo
  let data:RectangleLists x h I f:=
    ⟨rs,cs,frows,fcols,rwds,cwds,rnd,cnd,rkeys,ckeys,by rw [rank,fbase,←cfront,fm];exact ⟨w,slice⟩,
     by rw [frowptr,fbase],by rw [fbase,f31]⟩
  let output:=relocateState (program rowsAtFront).length (relocateState (gatherWindow 40).length
    (relocateState (program colsAtFront).length (relocateState (appendWindowOffset 0 (0,0)).length (run finalWindowCounts f'))))
  let result:RectangleLists x h I output:=⟨data.rows,data.cols,data.rowCount,data.colCount,data.rowWords,data.colWords,data.rowUnique,data.colUnique,data.rowKeys,data.colKeys,data.rankSlice,data.adjacency,data.live⟩
  refine ⟨_,output,result,execute_sequence _ _ _ _ _ _ _ e0 h0 (execute_sequence _ _ _ _ _ _ _ gr hg
    (execute_sequence _ _ _ _ _ _ _ e2 h2 (execute_sequence _ _ _ _ _ _ _ cell hs last))),
    halted_sequence _ _ _ (halted_sequence _ _ _ (halted_sequence _ _ _ (halted_sequence _ _ _ hl))),?_,frowptr,?_,?_,?_⟩
  · change 2+1+(u+1+(3+1+(v+1+3)))≤6562*(16*Nat.clog 2 (n+1)+66)+11*(rs.length+cs.length)+12
    change u≤(16*Nat.clog 2 (n+1)+66)*6561+11*rs.length at cu;omega
  · intro k lt
    exact (orig k (by rw [cfront];omega)).trans ((gm k (Or.inl (by rw [b31];exact lt))).trans (congrFun (run_memory rowsAtFront a) k))
  · intro k ok safe;simp [windowBookFields] at safe
    exact (fi k (by simp;tauto)).trans ((g'i k ok).trans ((ci k (by simp;tauto)).trans ((gi k ok).trans (bi k (by simp;tauto)))))
  · intro k ok;exact (congrFun (run_reals finalWindowCounts f') _).trans ((g're k ok).trans
      ((congrFun (run_reals colsAtFront e) _).trans ((grs k ok).trans (congrFun (run_reals rowsAtFront a) _))))
end NLARootBatch.MomentGeometry
end
