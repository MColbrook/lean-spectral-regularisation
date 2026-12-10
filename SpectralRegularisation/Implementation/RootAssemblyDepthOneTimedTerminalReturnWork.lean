module

public import SpectralRegularisation.Implementation.RootAssemblyPositiveTerminalChildWork
public import SpectralRegularisation.Implementation.RootAssemblySpecifiedChildTimedPublicWork
public import SpectralRegularisation.Implementation.RootAssemblyDecodedStageEstimateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16500
namespace NLARootDepthTwo
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLARootIndividualReference NLARootRecurrentSelector
  NLARootTerminalClock NLARootGeneralGenerator NLAExternalUniformMatrixBackend NLARootTerminalContinuation
  NLARootAssemblyGridOrigin NLARootAssemblyPrivateDescent
  NLARootTerminalCompact NLARootAssemblyPrivateArena NLARootAssemblyPrivateReturn NLARootAssemblyChildReceiver
open scoped Matrix.Norms.L2Operator

/-- At recursion depth one the program actually invokes the depth-two ordinary
solver on the packed smaller matrix and publishes the four parent fields. -/
theorem depth_one_parent_timed_estimate {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q)
    (be:UniformBackend) {C:ℝ} (adopt:FastRetainedAdoption sch C):
    ∃ (child:Program) (K D:ℝ),0<K ∧ 0<D ∧ ∀ (pre:Program) {p:Parameters} {A base:CMatrix p.n} {j scanTime preTime:ℕ}
      {b r s phys:MachineState} {old:ℕ→ℝ},
      p.depth=1 → RoundObservation p A base j b r s → RoundControls p b → execute secondSelector scanTime {b with pc:=0}=some s →
      Halted secondSelector s → accelerated p → s.indices 114016=0 → 0<s.indices 114013 →
      execute pre preTime (initialState p.n A p.delta)=some phys → Halted pre phys →
      Sim 0 (NLALiteralInputCopy.length p.n) old {s with pc:=0} {phys with pc:=0} → Clean 1 (NLALiteralInputCopy.length p.n) phys →
      ∃ (ticks u m:ℕ) (last par f:MachineState) (hm:m≤p.n) (e:Fin m ↪ Fin p.n) (z:ℂ),
        let o:=response 0 (NLALiteralInputCopy.length p.n) (p.n-m) f
        execute (correctedPublication pre child) ticks (initialState p.n A p.delta)=some last ∧ Halted (correctedPublication pre child) last ∧
        ticks≤2*preTime+6*u+1000000*(p.n+1)^3 ∧ Paid q R be C K D (p.n-m) (p.delta/64) u ∧
        m+s.indices 114013=p.n ∧ 0<p.n-m ∧ p.n-m<p.n ∧ (p.n-m)^50≤p.n^39 ∧
        ChildOutput (childMatrix p.n m par) (p.delta/64) o ∧ Post (p.n-m) (childMatrix p.n m par) (p.delta/64) o ∧
        decodeOutput p.n last.memory=assembledOutput hm A s par e o z ∧ MeasuredOutput hm A p.delta s par e o z ∧
        MeasuredFactors hm A p.delta s par e o z ∧
        StageEstimate p A (decodeOutput p.n last.memory) (childMatrix p.n m par) o:=by
  obtain ⟨child,K,D,hK,hD,solves⟩:=positive_terminal_child sch hq be adopt
  refine ⟨child,K,D,hK,hD,?_⟩
  intro pre p A base j scanTime preTime b r s phys old depth obs ctl scan halt accel ret bad first stopped sim clean
  obtain ⟨ticks,u,m,last,par,f,hm,e,z,ex,hh,clock,paid,count,pos,lt,zero,cut,sys,post,decoded,measured,factors⟩:=
    publish_specified_child_timed child (Paid q R be C K D) Post solves pre obs ctl scan halt accel ret bad first stopped sim clean
  have rate:=stage_estimate_of_publication obs ctl scan accel ret hm e _ z lt zero cut decoded measured factors
  exact ⟨ticks,u,m,last,par,f,hm,e,z,ex,hh,clock,paid,count,pos,lt,cut depth,sys,post,decoded,measured,factors,rate⟩
end NLARootDepthTwo
end
