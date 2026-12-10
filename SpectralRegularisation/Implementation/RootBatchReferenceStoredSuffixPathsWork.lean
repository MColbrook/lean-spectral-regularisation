module

public import SpectralRegularisation.Implementation.RootBatchReferenceAllSourcePathsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver NLANaturalIndexCode

def routeSourcePaths:List Assignment:=[
  .literal 190337 0,.add 190336 180012 190337,.add 190338 181220 190337,.add 190339 183048 190337,
  .sub 180012 180000 185150,.add 190330 181231 190337,.add 190340 31 190337]
def restoreSourceGroups:List Assignment:=[
  .add 180012 190336 190337,.add 181220 190338 190337,.add 183048 190339 190337]
def sourceSpatialPaths:=sequenceProgram (program routeSourcePaths) (sequenceProgram (countedGroups sourcePathBody) (program restoreSourceGroups))

theorem stored_suffix_paths {n d T:ℕ} (x:Fin (n-d)→ℂ) (a:MachineState) (pc:a.pc=0)
    (dim:a.indices 180000=n) (cut:a.indices 185150=d) (depth:a.indices 190302=T)
    (span:a.indices 181231+2*(n-d)≤a.indices 31)
    (words:∀ i:Fin (n-d),NLAPolynomialDegree.readComplex a.memory (a.indices 181231) i.val=x i)
    (rad:∀ i,‖x i‖≤2):
    ∃ t f,execute sourceSpatialPaths t a=some f ∧ Halted sourceSpatialPaths f ∧ t≤(n-d)*(28*(T+1)+45)+16 ∧
      f.indices 190340=a.indices 31 ∧ f.indices 31=a.indices 31+(n-d)*pathSize T ∧
      (∀ i,PathWords x T (a.indices 31) f.memory i) ∧
      (∀ y,y<a.indices 31 ∨ a.indices 31+(n-d)*pathSize T≤y → f.memory y=a.memory y) ∧
      f.indices 180012=a.indices 180012 ∧ f.indices 181220=a.indices 181220 ∧ f.indices 183048=a.indices 183048 ∧
      (∀ k,k≠31 → (k<190300 ∨ 190340<k) → f.indices k=a.indices k) ∧
      ∀ k,k<190300 ∨ 190321<k → f.registers k=a.registers k:=by
  obtain ⟨start,hs,_⟩:=program_correct routeSourcePaths a pc
  let b:={run routeSourcePaths a with pc:=0}
  have cnt:b.indices 180012=n-d:=by simp [b,routeSourcePaths,run,applyAssignment,destination,value,dim,cut]
  have src:b.indices 190330=a.indices 181231:=by simp [b,routeSourcePaths,run,applyAssignment,destination,value]
  have save0:b.indices 190336=a.indices 180012:=by simp [b,routeSourcePaths,run,applyAssignment,destination,value]
  have save1:b.indices 190338=a.indices 181220:=by simp [b,routeSourcePaths,run,applyAssignment,destination,value]
  have save2:b.indices 190339=a.indices 183048:=by simp [b,routeSourcePaths,run,applyAssignment,destination,value]
  have zero:b.indices 190337=0:=by simp [b,routeSourcePaths,run,applyAssignment,destination,value]
  have saved:b.indices 190340=a.indices 31:=by simp [b,routeSourcePaths,run,applyAssignment,destination,value]
  have bf:b.indices 31=a.indices 31:=by simp [b,routeSourcePaths,run,applyAssignment,destination,value]
  have T0:b.indices 190302=T:=by simpa [b,routeSourcePaths,run,applyAssignment,destination,value] using depth
  have bm:b.memory=a.memory:=run_memory _ _
  have input(i): b.memory (b.indices 190330+2*i.val)=(x i).re ∧ b.memory (b.indices 190330+2*i.val+1)=(x i).im:=by
    rw [src,bm];exact ⟨congrArg Complex.re (words i),congrArg Complex.im (words i)⟩
  obtain ⟨u,c,ex,hc,price,ff,path,mem,ix,rx⟩:=generate_all_source_paths x T b rfl cnt T0 (by rw [src,bf];exact span) input rad
  let e:={c with pc:=0}
  obtain ⟨fin,hf,_⟩:=program_correct restoreSourceGroups e rfl
  let f:=run restoreSourceGroups e
  have i0:e.indices 190336=a.indices 180012:=(ix _ (by decide) (by decide)).trans save0
  have i1:e.indices 190338=a.indices 181220:=(ix _ (by decide) (by decide)).trans save1
  have i2:e.indices 190339=a.indices 183048:=(ix _ (by decide) (by decide)).trans save2
  have z:e.indices 190337=0:=(ix _ (by decide) (by decide)).trans zero
  have restoreEq:f.indices 180012=a.indices 180012 ∧ f.indices 181220=a.indices 181220 ∧ f.indices 183048=a.indices 183048:=by
    simp [f,restoreSourceGroups,run,applyAssignment,destination,value,i0,i1,i2,z]
  have frame(k:ℕ)(k0:k≠180012)(k1:k≠181220)(k2:k≠183048):f.indices k=c.indices k:=by
    simp [f,e,restoreSourceGroups,run,applyAssignment,destination,value,Function.update_apply,k0,k1,k2]
  have fmem:f.memory=c.memory:=run_memory _ _
  have second:=execute_sequence _ _ _ _ _ _ _ ex hc fin
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ start hs second,halted_sequence _ _ _ (halted_sequence _ _ _ hf),
    ?_,(frame _ (by decide) (by decide) (by decide)).trans ((ix _ (by decide) (by decide)).trans saved),
    ?_,?_,?_,restoreEq.1,restoreEq.2.1,restoreEq.2.2,?_,?_⟩
  · change 7+1+(u+1+3)≤_;omega
  · change f.indices 31=_;rw [frame _ (by decide) (by decide) (by decide),ff,bf]
  · intro i;change PathWords x T (a.indices 31) f.memory i;rw [fmem,←bf];exact path i
  · intro y out;change f.memory y=_;rw [fmem];exact (mem y (by rw [bf];exact out)).trans (congrFun bm y)
  · intro k k31 outside;change f.indices k=_
    by_cases aa:k=180012
    · subst k;exact restoreEq.1
    by_cases bb:k=181220
    · subst k;exact restoreEq.2.1
    by_cases cc:k=183048
    · subst k;exact restoreEq.2.2
    rw [frame k aa bb cc,ix k (by simp [axisUsed];omega) (by omega)]
    change (run routeSourcePaths a).indices k=a.indices k
    apply run_index_outside;intro s ss eq
    have bad:k∈routeSourcePaths.map destination:=List.mem_map.mpr ⟨s,ss,eq.symm⟩
    simp [routeSourcePaths,destination] at bad;omega
  · intro k out;exact (congrFun (run_reals restoreSourceGroups e) k).trans ((rx k out).trans (congrFun (run_reals routeSourcePaths a) k))
end NLARootBatch.MomentGeometry
end
