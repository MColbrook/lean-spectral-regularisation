module

public import SpectralRegularisation.Implementation.RootSmallPreparationExecutionWork
public import SpectralRegularisation.Implementation.RootQueryRecoveryHandoffWork

@[expose] public section

/-! Actual ordinary-input small-degree entry through computed precision,
successful query geometry, and charged fresh-storage handoff. SplitGeometry
is just the non-thin part of the checked query interpretation, expressed in
the physical recovery ABI's count/tag/radius values. No query-state or future
trace is an input. Complete factor recovery and root children are separate. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecoveryEntry
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAUniformMatrixScheduler NLARootPrecisionProgram NLARootRecursiveFrames
  NLARootRadiusEndpoints NLAAnnulusQueryNumerics
open scoped BigOperators

def SplitGeometry (m B g h : ℕ) (distances : Fin m → ℝ) (cap radius : ℝ) (k tag : ℕ) : Prop :=
  (g ≤ k ∧ k ≤ h ∧ tag=1 ∧ 0 < radius ∧ radius < cap ∧
    (∀ i : Fin m,i.val < k → distances i ≤ (1-separationFraction m)*radius) ∧
    (∀ i : Fin m,k ≤ i.val → (1+separationFraction m)*radius ≤ distances i) ∧
    (∀ i : Fin m,distances i < radius ↔ i.val < k) ∧
    Nonempty ({i : Fin m // distances i < radius} ≃ Fin k)) ∨
  (h < k ∧ k ≤ m ∧ tag=2 ∧ 0 < radius ∧ radius < 4*threshold B ∧
    (∀ i : Fin m,distances i < radius ↔ i.val < k) ∧
    Nonempty ({i : Fin m // distances i < radius} ≃ Fin k) ∧
    ∃ f : Fin k → Fin m,Function.Injective f ∧ ∀ i,distances (f i) < 4*threshold B)

theorem successful_split (m B g h : ℕ) (distances : Fin m → ℝ) (cap : ℝ) (s : MachineState)
    (hOutcome : NLAAnnulusCountNormalizedOutcome.GeometricOutcome m B g h distances cap s)
    (hNonzero : s.indices 3≠0) :
    SplitGeometry m B g h distances cap (s.registers 2) (s.indices 1) (s.indices 3) := by
  rcases hOutcome with hThin|hCircle|hCluster
  · exact False.elim (hNonzero hThin.1)
  · obtain ⟨k,hg,hk,hTag,hCount,hPos,hBound,hIn,hOut,hIff,hEquiv⟩:=hCircle
    subst k
    exact Or.inl ⟨hg,hk,hTag,hPos,hBound,hIn,hOut,hIff,hEquiv⟩
  · obtain ⟨k,hk,hm,hTag,hCount,hPos,hBound,hIff,hEquiv,hCover⟩:=hCluster
    subst k
    exact Or.inr ⟨hk,hm,hTag,hPos,hBound,hIff,hEquiv,hCover⟩

def smallSources (radix : ℕ) : List Program := [NLARootSmallPreparationProgram.preparationProgram radix,
  NLARootQueryRecoveryHandoff.handoffProgram radix]

def smallSize (radix : ℕ) : ℕ := (NLARootSmallPreparationProgram.preparationProgram radix).length+38

def smallProgram (radix : ℕ) : Program := chainCode (smallSources radix) 0 (smallSize radix)++[.halt]

def smallClock (radix m b : ℕ) : ℕ := NLARootSmallPreparationExecution.preparationClock radix m b+
  3*Nat.clog 2 (precisionB m b+9)+37

theorem small_length (radix : ℕ) : (smallProgram radix).length=
    (NLASmallAnnulusCountNormalizedProgram.smallProgram radix).length+126 := by
  simp [smallProgram,smallSources,chainCode_length,NLARootSmallPreparationProgram.preparation_length,
    NLARootQueryRecoveryHandoff.handoff_length]

theorem small_halted (radix : ℕ) (s : MachineState) (hpc : s.pc=smallSize radix) :
    Halted (smallProgram radix) s := by
  have hSize : (chainCode (smallSources radix) 0 (smallSize radix)).length=smallSize radix := by
    simp [chainCode_length,smallSources,smallSize,NLARootQueryRecoveryHandoff.handoff_length]
  have h:=instruction_at_prefix (chainCode (smallSources radix) 0 (smallSize radix)) [] .halt
  rw [hSize] at h
  simpa only [Halted,smallProgram,hpc] using h

structure SmallOutput (radix m b source arena : ℕ) (p : ℂ[X]) (roots : Fin m → ℂ)
    (centre : ℂ) (radius : ℝ) (k tag : ℕ) (initial final : MachineState) : Prop where
  factor : p=∏ i,(X-C (roots i))
  unit : ∀ i,‖roots i‖ ≤ 1
  centre_bound : ‖centre‖ ≤ 9
  geometry : SplitGeometry m (precisionB m b) 1 (m-1) (fun i => ‖roots i-centre‖)
    (max (1+‖centre‖) (4*threshold (precisionB m b))) radius k tag
  degree_arg : final.indices 32000=m
  inner_degree : final.indices 32009=k
  bits_arg : final.indices 32010=b
  source_arg : final.indices 32002=source
  tag_arg : final.indices 32011=tag
  arena_arg : final.indices 32003=NLALargeAnnulusOuterHeadUpper.memoryEnd radix m (precisionB m b) arena
  frontier : final.indices 17=NLALargeAnnulusOuterHeadUpper.memoryEnd radix m (precisionB m b) arena
  fresh : source+2*(m+1) ≤ final.indices 32003
  query_before : NLAReadOnlyRadiiSetup.workspaceEnd radix m (precisionB m b) arena ≤ final.indices 32003
  centre_arg : (⟨final.registers 6100,final.registers 6101⟩:ℂ)=centre
  radius_arg : final.registers 6102=radius
  cache : ParentCache m b source arena (initial.indices 5) (initial.indices 33000) final
  words : ∀ j < m+1,readComplex final.memory source j=p.coeff j
  eta : final.registers 6000=threshold (precisionB m b)
  memory_frame : ∀ x,x < arena ∨ NLAReadOnlyRadiiSetup.workspaceEnd radix m (precisionB m b) arena ≤ x →
    final.memory x=initial.memory x
  index_frame : ∀ i,40000 ≤ i → final.indices i=initial.indices i
  real_frame : ∀ i,6200 ≤ i → final.registers i=initial.registers i

theorem SmallOutput.pc_transfer {radix m b source arena : ℕ} {p : ℂ[X]} {roots : Fin m → ℂ}
    {centre : ℂ} {radius : ℝ} {k tag : ℕ} {initial final : MachineState}
    (h : SmallOutput radix m b source arena p roots centre radius k tag initial final) (inputPC outputPC : ℕ) :
    SmallOutput radix m b source arena p roots centre radius k tag {initial with pc:=inputPC} {final with pc:=outputPC} := by
  exact ⟨h.factor,h.unit,h.centre_bound,h.geometry,h.degree_arg,h.inner_degree,h.bits_arg,h.source_arg,
    h.tag_arg,h.arena_arg,h.frontier,h.fresh,h.query_before,h.centre_arg,h.radius_arg,h.cache,h.words,
    h.eta,h.memory_frame,h.index_frame,h.real_frame⟩

theorem smallProgram_correct (radix m b source arena : ℕ) (hRadix : 2 ≤ radix)
    (hm : 2 ≤ m) (hSmall : m ≤ 200) (p : ℂ[X]) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 1) (hSeparate : source+2*(m+1) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=0) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hBits : initial.indices 4500=b)
    (hWords : ∀ j < m+1,readComplex initial.memory source j=p.coeff j) :
    ∃ roots : Fin m → ℂ,∃ centre radius,∃ k tag ticks final,
      execute (smallProgram radix) ticks initial=some final ∧ Halted (smallProgram radix) final ∧
      final.pc=smallSize radix ∧ ticks ≤ smallClock radix m b ∧
      SmallOutput radix m b source arena p roots centre radius k tag initial final := by
  obtain ⟨roots,centre,tq,queried,hQuery,hQueryHalt,hQueryPc,hQueryClock,hOutput⟩:=
    NLARootSmallPreparationExecution.preparationProgram_correct radix m b source arena hRadix hm hSmall
      p hMonic hDegree hDisk hSeparate {initial with pc:=0} rfl hM hSource hArena hBits hWords
  let k:=queried.indices 1
  let tag:=queried.indices 3
  let radius:=queried.registers 2
  have hNonzero : queried.indices 3≠0 := by rcases hOutput.success with h|h <;> omega
  have hSplit:=successful_split m (precisionB m b) 1 (m-1) (fun i => ‖roots i-centre‖)
    (max (1+‖centre‖) (4*threshold (precisionB m b))) queried hOutput.query.geometric hNonzero
  obtain ⟨result,hHandoff,hHandoffHalt,hHandoffPc,hDegreeArg,hInner,hBitsArg,hSourceArg,hTagArg,
    hArenaArg,hFront,hLower,hQueryBefore,hCentre,hRadius,hCache,hMemory,hIndex,hReal⟩:=
    NLARootQueryRecoveryHandoff.handoffProgram_correct radix m b source arena arena (precisionB m b)
      (initial.indices 5) (initial.indices 33000) k tag centre radius {queried with pc:=0} rfl
      hOutput.cache hOutput.query_degree hOutput.query_arena hOutput.query_budget rfl rfl hOutput.query.centre rfl
  let ticks:=tq+1+(3*Nat.clog 2 (precisionB m b+9)+35+1+0)
  have hTrace : ChainExecution (smallSources radix) initial ticks result :=
    ChainExecution.cons _ _ _ _ _ _ _ hQuery hQueryHalt
      (ChainExecution.cons _ _ _ _ _ _ _ hHandoff hHandoffHalt (ChainExecution.nil result))
  let final : MachineState:={result with pc:=smallSize radix}
  have hInitial : {initial with pc:=0}=initial := by rw [←hpc]
  have hAll : execute (smallProgram radix) ticks initial=some final := by
    have h:=chainExecution_compile hTrace [] [.halt] (smallSize radix)
    simpa [smallProgram,smallSources,hInitial] using h
  refine ⟨roots,centre,radius,k,tag,ticks,final,hAll,small_halted radix final rfl,rfl,?_,?_⟩
  · dsimp [ticks,smallClock]
    omega
  · refine ⟨hOutput.query.factor,hOutput.query.unit,hOutput.centre_bound,hSplit,hDegreeArg,hInner,
      hBitsArg,hSourceArg,hTagArg,hArenaArg,hFront,hSeparate.trans hLower,hQueryBefore,hCentre,hRadius,
      hCache,?_,?_,?_,?_,?_⟩
    · intro j hj
      change readComplex result.memory source j=p.coeff j
      rw [hMemory]
      exact hOutput.query.words j hj
    · exact (hReal 6000 (by simp)).trans hOutput.eta
    · intro x hx
      exact (congrFun hMemory x).trans (hOutput.memory_frame x hx)
    · intro i hi
      exact (hIndex i hi).trans (hOutput.index_frame i hi)
    · intro i hi
      exact (hReal i (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega)).trans (hOutput.real_frame i hi)

theorem smallProgram_in_caller (before after : Program) (stop : Instruction)
    (radix m b source arena : ℕ) (hRadix : 2 ≤ radix) (hm : 2 ≤ m) (hSmall : m ≤ 200)
    (p : ℂ[X]) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 1) (hSeparate : source+2*(m+1) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=before.length) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hBits : initial.indices 4500=b)
    (hWords : ∀ j < m+1,readComplex initial.memory source j=p.coeff j) :
    ∃ roots : Fin m → ℂ,∃ centre radius,∃ k tag ticks final,
      execute (embedProgram before (smallProgram radix) after stop) ticks initial=some final ∧
      (embedProgram before (smallProgram radix) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+smallSize radix ∧ ticks ≤ smallClock radix m b ∧
      SmallOutput radix m b source arena p roots centre radius k tag initial final := by
  obtain ⟨roots,centre,radius,k,tag,ticks,result,hRun,hHalt,hPc,hClock,hOutput⟩:=smallProgram_correct radix m b source arena
    hRadix hm hSmall p hMonic hDegree hDisk hSeparate {initial with pc:=0} rfl hM hSource hArena hBits hWords
  have hStart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hAll:=embedProgram_execute before (smallProgram radix) after stop ticks {initial with pc:=0} result hRun
  rw [hStart] at hAll
  have hOut:=hOutput.pc_transfer initial.pc (before.length+result.pc)
  have hInitial : {{initial with pc:=0} with pc:=initial.pc}=initial := by cases initial;rfl
  rw [hInitial] at hOut
  exact ⟨roots,centre,radius,k,tag,ticks,relocateState before.length result,hAll,
    embedProgram_halt_target before _ after stop result hHalt,congrArg (before.length+·) hPc,hClock,hOut⟩

end NLARootRecoveryEntry
end
