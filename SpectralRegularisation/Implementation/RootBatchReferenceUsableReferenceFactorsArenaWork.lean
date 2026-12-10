module

public import SpectralRegularisation.Implementation.RootAssemblyQRPhaseConsumerBanksWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedDirectoryExactArenaWork
public import SpectralRegularisation.Implementation.RootBatchReferenceQRDirectoryFactorArenaWork
public import SpectralRegularisation.Implementation.RootAssemblyQRDirectoryStoredBanksWork
public import SpectralRegularisation.Implementation.RootAssemblyQRPanelEstimatesWork
public import SpectralRegularisation.Implementation.RootAssemblyQRObservedTriangularBoundsWork
public import SpectralRegularisation.Implementation.RootAssemblyQRBothFactorsFromBatchWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedDirectoryEntryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferencePrecisionMachine NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups
  NLARootBatch.Packed NLARootRecurrentSelector NLAIndividualReferenceSelector NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator InnerProduct

theorem usable_factors_from_batch_exit_with_arena {p:Parameters} {A base:CMatrix p.n} {j v:ℕ} {s ready selected:MachineState}
    (obs:RoundObservation p A base j s ready selected) (controls:RoundControls p s)
    (scan:execute secondSelector v {s with pc:=0}=some selected) (done:Halted secondSelector selected) (flag:selected.indices 114016=2):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let bits:=fun i=>2^orderedLevel levels i
    let x:=fun side i=>observedSource side (physicalX p.n s) (physicalW p.n s) (sortedPermutation levels i)
    ∃ (t:ℕ) (f:MachineState) (Q R U V:CMatrix p.n),execute actualBatchFactors t {selected with pc:=0}=some f ∧ Halted actualBatchFactors f ∧
      t≤161000000*p.n^2*p.L ∧ f.indices 31≤selected.indices 31+11*p.n+200*(p.n+1)^3 ∧ QRPrefix le_rfl (x false) bits Q R ∧ QRPrefix le_rfl (x true) bits U V ∧ UnitColumns Q ∧ UnitColumns U ∧
      (∀ i j:Fin p.n,bankEntry f 178240 p.n j.val i.val=Q i j) ∧ (∀ i j:Fin p.n,bankEntry f 178241 p.n j.val i.val=R i j) ∧
      DenseFactors U V f ∧ f.indices 180012=NLARootBatch.OccupiedGroups.groupCount (orderedLevel levels) ∧
      SourceView p.n levels (physicalX p.n s) (physicalW p.n s) (physicalValues p.n s) (f.indices 180013) f ∧ (∀ j,StoredRun (orderedLevel levels) (f.indices 180013) j f.memory) ∧
      f.indices 180000=p.n ∧ f.indices 180013+5*p.n≤f.indices 31 ∧ f.indices 178240+denseSize p.n≤f.indices 178241 ∧ f.indices 178241+denseSize p.n≤f.indices 31 ∧
      (∀ i j, ‖R i j‖≤4) ∧ (∀ i j, ‖V i j‖≤4) ∧
      (∀ i, ‖mixedQRColumn (storedBasis f 178240 p.n) R i-x false i‖≤1/(groupScale (bits i))^8) ∧
      (∀ i j, i≤j → ‖(Qᴴ*Q-1) i j‖≤1/(groupScale (bits j))^2) ∧
      (∀ i, ‖mixedQRColumn (storedBasis f 178110 p.n) V i-x true i‖≤1/(groupScale (bits i))^8) ∧
      (∀ i j, i≤j → ‖(Uᴴ*U-1) i j‖≤1/(groupScale (bits j))^2):=by
  intro levels bits x
  obtain ⟨t,u,ordered,d,_,_,directory,dh,dir,startArea,ptr,source,st,dr,_⟩:=directory_from_batch_exit_with_arena obs controls scan done flag
  let z:MachineState:={d with pc:=0}
  have view:=source.transport (g:=z) source.live (fun _ _=>rfl) (fun _ _=>rfl)
  have cert:DirectoryComplete (orderedLevel levels) (ordered.indices 31) (ordered.indices 31+5*p.n) ordered.memory z:=
    ⟨dir.count,dir.cursor,dir.rows,dir.memory,dir.frontier⟩
  obtain ⟨w,g,Q,R,U,V,go,halt,bound,c₁,c₂,u₁,u₂,qread,rread,dense,ptr',count,_,src,rows,_,qspan,rspan,endG,dimension,area⟩:=stored_banks_after_directory_with_arena obs flag z rfl ordered.memory view cert ptr
  let out:=relocateState sortedDirectoryProgram.length g
  have frame:QRTableFrame g out:=⟨le_rfl,fun _ _=>rfl,fun _ _ _ _ _=>rfl,fun _ _=>rfl⟩
  have n1:1≤p.n:=by have :=p.order;omega
  have nl:1≤p.L:=p.level_positive
  have lg:Nat.clog 2 p.n≤p.n:=Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have lt:=Nat.mul_le_mul_right (64*p.n+7) lg
  have ns:p.n≤p.n^2:=by simpa [pow_two] using Nat.le_mul_of_pos_right p.n n1
  have sq:p.n^2≤p.n^2*p.L:=Nat.le_mul_of_pos_right _ nl
  have ln:p.n*p.L≤p.n^2*p.L:=Nat.mul_le_mul_right p.L ns
  have directorySpan : g.indices 180013+5*p.n≤g.indices 31 := by
    rw [ptr']
    exact dir.frontier.ge.trans endG
  have pR := observed_triangular_bounds obs flag false Q R c₁
  have pV := observed_triangular_bounds obs flag true U V c₂
  obtain ⟨errR,gramR⟩:=panel_estimates_of_prefix (s:=out) (port:=178240) qread c₁
  obtain ⟨errV,gramV⟩:=panel_estimates_of_prefix (s:=out) (port:=178110) dense.columns c₂
  rw [stored_basis_matrix (s:=out) (port:=178240) qread] at gramR
  rw [stored_basis_matrix (s:=out) (port:=178110) dense.columns] at gramV
  refine ⟨_,out,Q,R,U,V,execute_sequence _ _ _ d g (t+1+u) w directory dh go,halted_sequence _ _ _ halt,?_,show g.indices 31≤_ by change g.indices 31≤d.indices 31+_ at area;rw [startArea] at area;exact area,c₁,c₂,u₁,u₂,qread,rread,dense_factors_transport dense frame,count,?_,?_,dimension,directorySpan,qspan,rspan,pR,pV,errR,gramR,errV,gramV⟩
  · change t+1+u+1+w≤_
    nlinarith only [st,dr,bound,lt,ns,sq,ln,n1,nl]
  · change SourceView p.n levels _ _ _ (g.indices 180013) out
    rw [ptr']
    exact src.transport src.live (fun _ _=>rfl) (fun _ _=>rfl)
  · intro j
    change StoredRun (orderedLevel levels) (g.indices 180013) j g.memory
    rw [ptr']
    exact rows j
end NLARootMixedQR
end
