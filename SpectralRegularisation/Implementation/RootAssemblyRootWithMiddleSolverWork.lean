module

public import SpectralRegularisation.Implementation.RootAssemblyAllMiddleGeometryWork
public import SpectralRegularisation.Implementation.RootAssemblySpecifiedChildTimedPublicWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootDepthOne
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLARootIndividualReference NLARootRecurrentSelector NLARootAssemblyPrivateDescent NLARootAssemblyPrivateArena
  NLARootAssemblyPrivateReturn NLARootAssemblyChildReceiver NLARootAssemblyGridOrigin NLARootDepthTwo
open scoped Matrix.Norms.L2Operator

/-- A verified positive-order middle solver with any actual time predicate can
be inserted into the root's live retained branch. The parent publishes the
four output fields and meets all seven original clauses with exponent 20/3. -/
theorem root_with_middle_solver (child:Program) (Paid:ℕ→ℝ→ℕ→Prop)
    (solves:∀ (d:ℕ) (X:CMatrix d) (δ:ℝ),0<d → ‖X‖≤1 → 0<δ → δ<1/2 →
      ∃ (u:ℕ) (f:MachineState),execute child u (initialState d X δ)=some f ∧ Halted child f ∧
      Paid d δ u ∧ ChildOutput X δ (decodeOutput d f.memory) ∧ MiddleAnswer d X δ (decodeOutput d f.memory)) :
    ∀ (pre:Program) {p:Parameters} {A base:CMatrix p.n} {j scanTime preTime:ℕ} {b r s phys:MachineState} {old:ℕ→ℝ},
    p.depth=0 → RoundObservation p A base j b r s → RoundControls p b → execute secondSelector scanTime {b with pc:=0}=some s →
    Halted secondSelector s → accelerated p → s.indices 114016=0 → 0<s.indices 114013 →
    execute pre preTime (initialState p.n A p.delta)=some phys → Halted pre phys →
    Sim 0 (NLALiteralInputCopy.length p.n) old {s with pc:=0} {phys with pc:=0} → Clean 1 (NLALiteralInputCopy.length p.n) phys →
    ∃ (ticks u m:ℕ) (last:MachineState),
      execute (correctedPublication pre child) ticks (initialState p.n A p.delta)=some last ∧
      Halted (correctedPublication pre child) last ∧ ticks≤2*preTime+6*u+1000000*(p.n+1)^3 ∧
      Paid (p.n-m) (p.delta/64) u ∧ m+s.indices 114013=p.n ∧ 0<p.n-m ∧ p.n-m<p.n ∧
      (p.n-m)^1000≤p.n^947 ∧ CorrectOutput A p.delta threeStageConstant (decodeOutput p.n last.memory):=by
  intro pre p A base j scanTime preTime b r s phys old depth obs ctl scan halt accel flag bad ep hp sim clean
  obtain ⟨ticks,u,m,last,par,f,hm,e,z,ex,hh,clock,paid,count,pos,lt,zero,one,sys,post,decoded,measured,factors⟩:=
    publish_specified_child_timed child Paid MiddleAnswer solves pre obs ctl scan halt accel flag bad ep hp sim clean
  have stage:=stage_estimate_of_publication obs ctl scan accel flag hm e _ z lt zero one decoded measured factors
  exact ⟨ticks,u,m,last,ex,hh,clock,paid,count,pos,lt,zero depth,correct_from_middle_answer depth stage pos sys post⟩

/-- Only the actual live middle-batch completion is assumed here. The retained
root then uses one fixed child down all its small and large middle branches. -/
theorem root_with_middle_batch_completion :
    ∃ pilot:Program,∀ batch:Program,MiddleBatchCompletion pilot batch →
    ∃ child:Program,∀ (pre:Program) {p:Parameters} {A base:CMatrix p.n} {j scanTime preTime:ℕ}
      {b r s phys:MachineState} {old:ℕ→ℝ},p.depth=0 →
      RoundObservation p A base j b r s → RoundControls p b → execute secondSelector scanTime {b with pc:=0}=some s →
      Halted secondSelector s → accelerated p → s.indices 114016=0 → 0<s.indices 114013 →
      execute pre preTime (initialState p.n A p.delta)=some phys → Halted pre phys →
      Sim 0 (NLALiteralInputCopy.length p.n) old {s with pc:=0} {phys with pc:=0} → Clean 1 (NLALiteralInputCopy.length p.n) phys →
      ∃ ticks u m last,execute (correctedPublication pre child) ticks (initialState p.n A p.delta)=some last ∧
        Halted (correctedPublication pre child) last ∧ ticks≤2*preTime+6*u+1000000*(p.n+1)^3 ∧
        m+s.indices 114013=p.n ∧ 0<p.n-m ∧ p.n-m<p.n ∧ (p.n-m)^1000≤p.n^947 ∧
        CorrectOutput A p.delta threeStageConstant (decodeOutput p.n last.memory):=by
  obtain ⟨pilot,build⟩:=middle_program_of_batch_completion
  refine ⟨pilot,?_⟩
  intro batch complete
  obtain ⟨child,solves⟩:=build batch complete
  have joint:∀ (d:ℕ) (X:CMatrix d) (δ:ℝ),0<d → ‖X‖≤1 → 0<δ → δ<1/2 →
      ∃ (u:ℕ) (f:MachineState),execute child u (initialState d X δ)=some f ∧ Halted child f ∧
        True ∧ ChildOutput X δ (decodeOutput d f.memory) ∧ MiddleAnswer d X δ (decodeOutput d f.memory):=by
    intro d X δ pos normX hd hh
    obtain ⟨u,f,ec,hc,sys,small,large⟩:=solves d X δ pos normX hd hh
    exact ⟨u,f,ec,hc,trivial,sys,small,large⟩
  refine ⟨child,?_⟩
  intro pre p A base j scanTime preTime b r s phys old depth obs ctl scan halt accel flag bad ep hp sim clean
  obtain ⟨ticks,u,m,last,ec,hc,price,_,count,pos,lt,power,ok⟩:=
    root_with_middle_solver child (fun _ _ _=>True) joint pre depth obs ctl scan halt accel flag bad ep hp sim clean
  exact ⟨ticks,u,m,last,ec,hc,price,count,pos,lt,power,ok⟩
end NLARootDepthOne
end
