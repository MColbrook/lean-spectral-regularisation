module

public import SpectralRegularisation.Implementation.RootAssemblyRRowsFromDenseBanksWork
public import SpectralRegularisation.Implementation.RootAssemblyRGroupBitBudgetWork
public import SpectralRegularisation.Implementation.RootAssemblyQOriginalBatchRecordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
namespace NLARootBatch.FinalQ
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootBatch.ReferencePrecision
  NLAIndividualReferenceSelector NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups
  NLARootBatch.TriangularPreparation NLARootMixedQR
open scoped Matrix.Norms.L2Operator

theorem before_r_from_factor_words {p:Parameters} {ready z f:MachineState} {U R V:CMatrix p.n}
    (writtenRight:f.indices 183040=z.indices 31)
    (writtenLeft:f.indices 183041=z.indices 31+21*(z.indices 180012+1))
    (top:f.indices 31=z.indices 31+42*(z.indices 180012+1)+8*(p.n*p.n)+12*p.n)
    (old:∀ y,y<z.indices 31 → f.memory y=z.memory y)
    (keep:∀ k,k∈persistentPorts → k≠183040 → k≠183041 → f.indices k=z.indices k)
    (dim:z.indices 180000=p.n)
    (cnt:z.indices 180012=groupCount (orderedLevel (fun i:Fin p.n=>recordLevel p.L (weight ready i))))
    (rows:∀ g,StoredRun (orderedLevel (fun i:Fin p.n=>recordLevel p.L (weight ready i))) (z.indices 180013) g z.memory)
    (dir:z.indices 180013+5*p.n≤z.indices 31)
    (readRight:∀ i j:Fin p.n,bankEntry z 178241 p.n j.val i.val=R i j)
    (dense:DenseFactors U V z) (rightLive:z.indices 178241+denseSize p.n≤z.indices 31)
    (rightBound:∀ i j,‖R i j‖≤4) (leftBound:∀ i j,‖V i j‖≤4):
    BeforeObservedR (orderedLevel (fun i:Fin p.n=>recordLevel p.L (weight ready i)))
      (fun side=>if side then V else R) f := by
  let level:=orderedLevel (fun i:Fin p.n=>recordLevel p.L (weight ready i))
  have leCount:=count_le_dimension level
  have topLe:z.indices 31≤f.indices 31:=by omega
  have dirPtr:=keep 180013 (by decide) (by decide) (by decide)
  have rp:=keep 178241 (by decide) (by decide) (by decide)
  have lp:=keep 178111 (by decide) (by decide) (by decide)
  have rc:z.indices 180012=groupCount level:=cnt
  have leftLive:=dense.live
  refine ⟨p.order,(keep 180000 (by decide) (by decide) (by decide)).trans dim,
    (keep 180012 (by decide) (by decide) (by decide)).trans cnt,?_,?_,?_,?_,?_,?_,
    observed_group_dimension_budget p ready⟩
  · intro g
    rw [dirPtr]
    obtain ⟨a,b,c,d,e⟩:=rows g
    have ix:g.val<groupCount level:=g.isLt
    exact ⟨(old _ (by omega)).trans a,(old _ (by omega)).trans b,(old _ (by omega)).trans c,
      (old _ (by omega)).trans d,(old _ (by omega)).trans e⟩
  · intro side;change f.indices (descriptorArenaPort side)+21*(groupCount level+1)≤f.indices 31
    cases side <;> simp only [descriptorArenaPort,Bool.false_eq_true,if_false,if_true]
    · rw [writtenRight,←rc];omega
    · rw [writtenLeft,←rc];omega
  · intro side;change f.indices 180013+5*groupCount level≤f.indices (descriptorArenaPort side)
    cases side <;> simp only [descriptorArenaPort,Bool.false_eq_true,if_false,if_true]
    · rw [dirPtr,writtenRight];omega
    · rw [dirPtr,writtenLeft];omega
  · intro side;cases side
    · change f.indices 178241+denseSize p.n≤f.indices 31;rw [rp];exact rightLive.trans topLe
    · change f.indices 178111+denseSize p.n≤f.indices 31;rw [lp];exact leftLive.trans topLe
  · intro side i j;cases side
    · change bankEntry f 178241 p.n j.val i.val=R i j
      exact (bank_entry_of_prefix _ _ _ _ rp rightLive j.isLt i.isLt old).trans (readRight i j)
    · change bankEntry f 178111 p.n j.val i.val=V i j
      exact (bank_entry_of_prefix _ _ _ _ lp leftLive j.isLt i.isLt old).trans (dense.triangular i j)
  · intro side;cases side;exact rightBound;exact leftBound

end NLARootBatch.FinalQ
end
