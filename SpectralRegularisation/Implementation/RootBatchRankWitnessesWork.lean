module

public import SpectralRegularisation.Implementation.RootBatchRankPersistentLibraryWork
public import SpectralRegularisation.Implementation.RootBatchCompleteRankMeasuredCommitWork
public import SpectralRegularisation.Implementation.RootBatchCompleteRankMeasuredExitWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 85000
set_option maxHeartbeats 3200000
namespace NLARootBatch.ReferenceStarter
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision
 NLARootBatch.PrecisionGroups NLARootBatch.MomentConstruction NLAIndividualReferenceSelector NLARootIndividualReference NLARootLocalStagePotential
 NLARootBatch.OccupiedGroups NLARootBatch.GroupDriver NLAResolventTrueVectors NLARootBatch.Log NLARootBatch.Log.Pack NLARootBatch.FinalQ NLARootBatch.FactoredPerturbation
open scoped Matrix.Norms.L2Operator
open NLARootBatch.ExactHead NLARootBatch.TriangularPreparation
open NLARootBatch.Pairing NLARootBatch.Gather NLARootGeneralCandidate NLARootBatch.ExactHead
open NLAFFTClientCauchyDenseTailData NLAResolventVectorAccuracy
open NLARootBatch.RankStorage
open NLARootBatch.MomentGeometry NLARootBatch.LocalTarget NLARootMixedQR NLALocalIterationMixedMomentExecutionData NLARootBatch.MomentEmbed
open NLARootBatch.ActualTrial NLARootBatch.Proxy NLARootBatch.Packed NLARootBatch.Log.Correction NLARootTerminalContinuation
open scoped Matrix.Norms.L2Operator
structure ObservedBatch (p:Parameters)(A base:CMatrix p.n)(j:ℕ)(initial:MachineState) where
  ref : MachineState
  ready : MachineState
  selected : MachineState
  observation : RoundObservation p A base j ref ready selected
  flagged : selected.indices 114016=2
  original : SourceData p.n 1 1
  X : original.X₀=physicalX p.n ref
  W : original.W₀=physicalW p.n ref
  eigenvalues : original.eigenvals=physicalValues p.n ref
  startClose : frob (original.B-physicalB p.n initial)≤eta p
  startDiscriminant : (1-1/(500*(p.n:ℝ)^3))*‖(physicalB p.n initial).charpoly.discr‖≤‖original.B.charpoly.discr‖
  Q : CMatrix p.n
  R : CMatrix p.n
  U : CMatrix p.n
  V : CMatrix p.n
  qr : ∀side,let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
             QRPrefix le_rfl (fun i=>observedSource side (physicalX p.n ref) (physicalW p.n ref) (sortedPermutation lv i))
             (fun i=>2^orderedLevel lv i) (if side then U else Q) (if side then V else R)
  groupWords : Bool→ℕ→ℕ
  matrixWords : Bool→ℕ→ℕ→ℂ
  floor : Bool→ℕ
  digits : Bool→ℕ→ℕ→ℤ
  digitBounds : ∀side,∀i<p.n,∀j<p.n,-(penaltyHeight p:ℤ)≤digits side i j ∧ digits side i j≤(penaltyHeight p:ℤ)
  digitError : ∀side,∀i j:Fin p.n,|penaltyMesh p*(digits side i.val j.val:ℝ)-part side (physicalE p.n initial i j)|≤penaltyMesh p
  logBase : ℕ
  anchor : ℕ
namespace ObservedBatch
variable {p:Parameters}{A base:CMatrix p.n}{j:ℕ}{initial:MachineState}
abbrev levels (b:ObservedBatch p A base j initial):Fin p.n→ℕ:=fun i=>recordLevel p.L (weight b.ready i)
abbrev cut (b:ObservedBatch p A base j initial):ℕ:=highCount (orderedLevel b.levels) (spatialCutoff p.n)
abbrev staging (b:ObservedBatch p A base j initial):ℕ:=recordBase p.n b.logBase (paperK p.n+1)
abbrev limit (b:ObservedBatch p A base j initial):ℕ:=b.staging+4*(p.n*p.n)
abbrev startPoint (b:ObservedBatch p A base j initial):Point p.n:=⟨b.original.B,physicalE p.n initial⟩
abbrev point (b:ObservedBatch p A base j initial)(k:ℕ)(s:MachineState):Point p.n:=
  ⟨logMatrix (physicalX p.n b.ref) (physicalW p.n b.ref) (physicalValues p.n b.ref) k b.logBase s.memory,
   proxyMatrix (physicalE p.n initial) (recordBase p.n b.logBase 1) k s.memory⟩
abbrev Libraries (b:ObservedBatch p A base j initial)(s:MachineState):Prop:=
  RankLibraries (p:=p) b.original (physicalX p.n b.ref) (physicalW p.n b.ref) b.Q b.R b.U b.V
    (physicalValues p.n b.ref) b.levels b.cut (spatialCutoff p.n) b.logBase b.limit b.groupWords b.matrixWords b.floor b.digits s
structure Entry (b:ObservedBatch p A base j initial)(k:ℕ)(s:MachineState):Prop where
  libraries : b.Libraries s
  log : LoggedReference p k b.logBase (physicalX p.n b.ref) (physicalW p.n b.ref) (physicalValues p.n b.ref) s
  bases : BasesBeforeLog p.n b.logBase s
  ledger : AcceptedLedger p b.startPoint (b.point k s) k (physicalValues p.n b.ref)
  proxy : physicalE p.n s=physicalE p.n initial
  first : s.indices 130801=recordBase p.n b.logBase 1
  radius : s.registers 106180=p.radius
  delta : s.registers 90000=p.delta
  mesh : s.registers 131163=penaltyMesh p
  threshold : s.indices 107700=paperM p.n p.depth
  cap : s.indices 107710=paperK p.n
  frontier : s.indices 31=b.anchor
  reset : s.indices 194050=b.anchor

/-- All values in this record refer to the same freshly scored rank. The
    original source tables and the measured selection are kept in execution order. -/
structure Scored (b:ObservedBatch p A base j initial)(k:ℕ)(tested:MachineState) where
  incoming : MachineState
  entry : b.Entry k incoming
  r : ℕ
  l : ℕ
  source : SourceData p.n r l
  nr : 0<r ∧ r≤k+1
  nl : 0<l ∧ l≤k+1
  sameX : source.X₀=physicalX p.n b.ref
  sameW : source.W₀=physicalW p.n b.ref
  samePoles : source.eigenvals=physicalValues p.n b.ref
  height : source.H=H p
  sameMatrix : source.B=(b.point k incoming).B
  nodes : Fin p.n→ℂ
  selected : Selected source nodes
  simple : Function.Injective nodes
  matchedRoots : ∀i,‖nodes i-source.μ i‖≤eta p*source.H⁻¹^(100*p.n)
  near : ∀i,‖nodes i-source.μ i‖≤source.H⁻¹^(60*p.n)
  groupState : MachineState
  groups : ReachedGroupSources (p:=p) source b.limit b.ready groupState
  tails : ∀side,tailAddress side groupState+21≤groupState.indices 183049
  moment : MachineState
  width : ℕ
  measure : RealMomentSource source nodes selected width moment
  oldGroups : (∀x,x<groupState.indices 31 → moment.memory x=groupState.memory x)
  groupTop : groupState.indices 31≤moment.indices 31
  directory : ∀i∈[183040,183041,180012],moment.indices i=groupState.indices i
  originalExit : ExitSource (p:=p) source nodes selected b.levels (fun side=>if side then b.V else b.R)
    b.cut (groupState.indices 180013) (groupState.indices 31) k b.logBase moment
  log : LoggedReference p k b.logBase (physicalX p.n b.ref) (physicalW p.n b.ref) (physicalValues p.n b.ref) moment
  bases : BasesBeforeLog p.n b.logBase moment
  pencil : StoredPencilEntries p source (physicalX p.n b.ref) (physicalW p.n b.ref) b.logBase k moment
  mem : StaticRankMemory (orderedLevel b.levels) b.logBase b.limit incoming moment
  growth : incoming.indices 31≤moment.indices 31
  controls : ∀i∈sourceAndDirectoryPorts,moment.indices i=incoming.indices i ∧ moment.registers i=incoming.registers i
  readPorts : ∀i∈persistentHeadPorts,moment.indices i=incoming.indices i
  sameProxy : physicalE p.n moment=physicalE p.n incoming
  loggedProxy : proxyMatrix (physicalE p.n moment) (recordBase p.n b.logBase 1) k moment.memory=
    proxyMatrix (physicalE p.n incoming) (recordBase p.n b.logBase 1) k incoming.memory
  score : Fin p.n→ℝ
  tests : TargetCountWords source nodes selected width moment tested score
  frozen : FrozenMeasuredScores (p:=p) source score (markedLabels score (M p)).toFinset tested
  controlsAfterCount : ∀i∈fullMeasurePorts,tested.indices i=moment.indices i ∧ tested.registers i=moment.registers i
  countFrontier : tested.indices 31=moment.indices 31+136*p.n+8*width+4
  returnedExit : ExitSource (p:=p) source nodes selected b.levels (fun side=>if side then b.V else b.R)
    b.cut (groupState.indices 180013) (groupState.indices 31) k b.logBase tested
  baseline : StoredMatrix (source.X₀*diagonal source.eigenvals*source.W₀) 120001 tested
  proxyAfterCount : proxyMatrix (physicalE p.n tested) (recordBase p.n b.logBase 1) k tested.memory=
    proxyMatrix (physicalE p.n moment) (recordBase p.n b.logBase 1) k moment.memory

end ObservedBatch
end NLARootBatch.ReferenceStarter
end
