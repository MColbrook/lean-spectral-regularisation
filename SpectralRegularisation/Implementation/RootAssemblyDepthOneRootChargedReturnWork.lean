module

public import SpectralRegularisation.Implementation.RootAssemblyDepthOneQuarticParentWork
public import SpectralRegularisation.Implementation.RootTerminalRecursivePriceWork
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

/-- The actual depth-two program launched by a real depth-one retained scan is
charged at the original cubic rate using both physically matched dimension
reductions and the two factors of 64 in its tolerance. -/
theorem root_charged_depth_one_publication {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q)
    (be:UniformBackend) {C:ℝ} (adopt:FastRetainedAdoption sch C):
    ∃ (child:Program) (K:ℝ),0<K ∧ ∀ (pre:Program) (N:ℕ) (δ:ℝ) {p:Parameters} {A base:CMatrix p.n} {j scanTime preTime:ℕ}
      {b r s phys:MachineState} {old:ℕ→ℝ},
      2≤N → p.n≤N → p.n^1000≤N^947 → p.delta=δ/64 → 0<δ → δ≤1 → p.depth=1 → RoundObservation p A base j b r s → RoundControls p b → execute secondSelector scanTime {b with pc:=0}=some s →
      Halted secondSelector s → accelerated p → s.indices 114016=0 → 0<s.indices 114013 →
      execute pre preTime (initialState p.n A p.delta)=some phys → Halted pre phys →
      Sim 0 (NLALiteralInputCopy.length p.n) old {s with pc:=0} {phys with pc:=0} → Clean 1 (NLALiteralInputCopy.length p.n) phys →
      ∃ (ticks u m:ℕ) (last par f:MachineState) (hm:m≤p.n) (e:Fin m ↪ Fin p.n) (z:ℂ),
        let o:=response 0 (NLALiteralInputCopy.length p.n) (p.n-m) f
        execute (correctedPublication pre child) ticks (initialState p.n A p.delta)=some last ∧ Halted (correctedPublication pre child) last ∧
        ticks≤2*preTime+6*u+1000000*(p.n+1)^3 ∧ QuarticPaid K (p.n-m) (p.delta/64) u ∧
        (u:ℝ)≤20+(K*13^12)*(N:ℝ)^3*(Real.log ((N:ℝ)/δ))^12 ∧
        (ticks:ℝ)≤2*(preTime:ℝ)+120+6*(K*13^12)*(N:ℝ)^3*(Real.log ((N:ℝ)/δ))^12+1000000*((p.n:ℝ)+1)^3 ∧
        m+s.indices 114013=p.n ∧ 0<p.n-m ∧ p.n-m<p.n ∧ (p.n-m)^50≤p.n^39 ∧
        ChildOutput (childMatrix p.n m par) (p.delta/64) o ∧ Post (p.n-m) (childMatrix p.n m par) (p.delta/64) o ∧
        decodeOutput p.n last.memory=assembledOutput hm A s par e o z ∧ MeasuredOutput hm A p.delta s par e o z ∧
        MeasuredFactors hm A p.delta s par e o z ∧
        StageEstimate p A (decodeOutput p.n last.memory) (childMatrix p.n m par) o:=by
  obtain ⟨child,K,hK,run⟩:=depth_one_quartic_parent_return sch hq be adopt
  refine ⟨child,K,hK,?_⟩
  intro pre N δ p A base j scanTime preTime b r s phys old hn sub first tol pos small depth obs ctl scan halt accel flag bad ep hp sim clean
  obtain ⟨ticks,u,m,last,par,f,hm,e,z,ex,hh,relative,price,count,nd,lt,cut,sys,post,decoded,measured,factors,stage⟩:=
    run pre depth obs ctl scan halt accel flag bad ep hp sim clean
  have low:=recursive_quartic_charge hn nd (lt.le.trans sub) first cut pos small hK.le
  have eq:p.delta/64=δ/4096:=by rw [tol];ring
  have billed:(u:ℝ)≤20+(K*13^12)*(N:ℝ)^3*(Real.log ((N:ℝ)/δ))^12:=by
    have paid:=price
    unfold QuarticPaid at paid
    rw [eq] at paid
    linarith only [paid,low]
  have parent:(ticks:ℝ)≤2*(preTime:ℝ)+120+6*(K*13^12)*(N:ℝ)^3*(Real.log ((N:ℝ)/δ))^12+1000000*((p.n:ℝ)+1)^3:=by
    have realBound:=(Nat.cast_le (α:=ℝ)).mpr relative
    push_cast at realBound
    linarith only [realBound,billed]
  exact ⟨ticks,u,m,last,par,f,hm,e,z,ex,hh,relative,price,billed,parent,count,nd,lt,cut,sys,post,decoded,measured,factors,stage⟩
end NLARootDepthTwo
end
