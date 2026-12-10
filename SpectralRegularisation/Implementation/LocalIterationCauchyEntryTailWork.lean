module

public import SpectralRegularisation.Implementation.LocalIterationCauchyEntryScalarStageWork

@[expose] public section

/-! Two actual complex-copy calls install the internally computed scalar
Cauchy values and derivatives in reserved entry-major matrix blocks.
The source rows and earlier output intervals are protected by the full
memory/register frames. The whole entry endpoint constructs this stage
internally from its preceding executed scalar stage. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyEntryTail
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLAUniformMatrixScheduler NLALocalIterationCauchyEntryProgram
  NLALocalIterationCauchyEntryData NLALocalIterationCauchyEntryCache
  NLALocalIterationCauchyEntryBounds

theorem tail_trace (initial middle : MachineState) (hBefore : SourcesBefore initial)
    (hMiddle : NLALocalIterationCauchyEntryScalarStage.Result initial middle) :
    ∃ ticks final,ChainExecution (sources.drop 2) middle ticks final ∧
      ticks ≤ 24*queries initial+45 ∧
      NLALocalIterationCauchyEntryData.Result initial final := by
  let n:=order initial
  let m:=queries initial
  let B:=NLALocalIterationCauchyEntryData.frontier initial
  let V:=valueTarget initial
  let D:=derivativeTarget initial
  let VS:=NLALocalIterationScalarCauchyJetProgram.valueBase n m B
  let DS:=NLALocalIterationScalarCauchyJetProgram.derivativeBase n m B
  let F:=NLALocalIterationScalarCauchyJetProgram.finalEnd n m B
  have hGeom:=scalar_layout n m B
  have hVO : V+2*m ≤ B:=hBefore.value_output
  have hDO : D+2*m ≤ B:=hBefore.derivative_output
  let a:=run valueCopyAssignments {middle with pc:=0}
  obtain ⟨heA,hhA,hpA⟩:=program_correct valueCopyAssignments {middle with pc:=0} rfl
  obtain ⟨ca,hDA,hFA,hMA,hVSA,hVA⟩:=value_copy_values
    (t:={middle with pc:=0}) (hMiddle.cache.transfer (fun _ _ _=>rfl))
    VS DS F hMiddle.value_pointer hMiddle.derivative_pointer hMiddle.final_frontier
  have hSepV : V+2*m ≤ VS ∨ VS+2*m ≤ V:=Or.inl (hVO.trans hGeom.1)
  obtain ⟨tV,cv,heV,hhV,hpV,htV,hMV,hVV,hEV,hValues,hmV,hiV,hrV⟩:=
    NLAComplexArrayCopy.copyProgram_correct m VS V hSepV {a with pc:=0} rfl hMA hVSA hVA
  have ccV : Cache initial cv:=ca.transfer (fun i hi _=>
    hiV i (by omega) (by simp;omega))
  have hDV : cv.indices 112620=DS:=
    (hiV 112620 (by decide) (by simp)).trans hDA
  have hFV : cv.indices 112621=F:=
    (hiV 112621 (by decide) (by simp)).trans hFA
  let b:=run derivativeCopyAssignments {cv with pc:=0}
  obtain ⟨heB,hhB,hpB⟩:=program_correct derivativeCopyAssignments {cv with pc:=0} rfl
  obtain ⟨cb,hDB,hFB,hMB,hDSB,hDBout⟩:=derivative_copy_values
    (t:={cv with pc:=0}) (ccV.transfer (fun _ _ _=>rfl)) DS F hDV hFV
  have hSepD : D+2*m ≤ DS ∨ DS+2*m ≤ D:=Or.inl (hDO.trans hGeom.2.1)
  obtain ⟨tD,cd,heD,hhD,hpD,htD,hMD,hDD,hED,hDerivatives,hmD,hiD,hrD⟩:=
    NLAComplexArrayCopy.copyProgram_correct m DS D hSepD {b with pc:=0} rfl hMB hDSB hDBout
  have ccD : Cache initial cd:=cb.transfer (fun i hi _=>
    hiD i (by omega) (by simp;omega))
  have hFD : cd.indices 112621=F:=
    (hiD 112621 (by decide) (by simp)).trans hFB
  let raw:=run returnAssignments {cd with pc:=0}
  obtain ⟨heReturn,hhReturn,hpReturn⟩:=program_correct returnAssignments {cd with pc:=0} rfl
  have hFinal : raw.indices 17=F:=
    return_values (t:={cd with pc:=0}) (ccD.transfer (fun _ _ _=>rfl)) F hFD
  have hmA : a.memory=middle.memory:=run_memory _ _
  have hmB : b.memory=cv.memory:=run_memory _ _
  have hmReturn : raw.memory=cd.memory:=run_memory _ _
  have hrA : a.registers=middle.registers:=run_reals _ _
  have hrB : b.registers=cv.registers:=run_reals _ _
  have hrReturn : raw.registers=cd.registers:=run_reals _ _
  let ticks:=4+1+(tV+1+(3+1+(tD+1+(1+1+0))))
  have hTrace : ChainExecution (sources.drop 2) middle ticks raw:=
    ChainExecution.cons _ _ middle a raw 4 _ heA hhA
      (ChainExecution.cons _ _ a cv raw tV _ heV hhV
      (ChainExecution.cons _ _ cv b raw 3 _ heB hhB
      (ChainExecution.cons _ _ b cd raw tD _ heD hhD
      (ChainExecution.cons _ [] cd raw raw 1 0 heReturn hhReturn (ChainExecution.nil raw)))))
  have hVSource (j : ℕ) (hj : j<m) : readComplex a.memory VS j=
      NLAScalarCauchyNumeratorAlgebra.cauchySum n
        (poleWords initial) (leftWords initial) (rightWords initial) (queryWords initial j) := by
    rw [hmA]
    have h:=hMiddle.values j hj
    rwa [hMiddle.value_pointer] at h
  have hDSource (j : ℕ) (hj : j<m) : readComplex b.memory DS j=
      NLALocalIterationCauchyDerivativeAlgebra.derivativeSum n
        (poleWords initial) (leftWords initial) (rightWords initial) (queryWords initial j) := by
    rw [hmB,readComplex_frame a.memory cv.memory DS V (2*m) j hmV
      (Or.inr (by have h:=hGeom.2.1;omega)),hmA]
    have h:=hMiddle.derivatives j hj
    rwa [hMiddle.derivative_pointer] at h
  refine ⟨ticks,raw,hTrace,by dsimp [ticks];omega,hFinal,?_,?_,?_,?_,?_⟩
  · intro j hj
    change readComplex raw.memory V j=_
    rw [hmReturn]
    have hSep : V+2*j+2 ≤ D ∨ D+2*m ≤ V+2*j := by
      rcases hBefore.outputs_separate with h|h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    rw [readComplex_frame b.memory cd.memory V D (2*m) j hmD hSep,hmB]
    exact (hValues j hj).trans (hVSource j hj)
  · intro j hj
    change readComplex raw.memory D j=_
    rw [hmReturn]
    exact (hDerivatives j hj).trans (hDSource j hj)
  · intro x hxV hxD hxB
    exact (congrFun hmReturn x).trans ((hmD x hxD).trans
      ((congrFun hmB x).trans ((hmV x hxV).trans
      ((congrFun hmA x).trans (hMiddle.memory x hxB)))))
  · intro i hi h99 h112 hout
    have copyV : cv.indices i=a.indices i:=hiV i (by omega) (by simp;omega)
    have copyD : cd.indices i=b.indices i:=hiD i (by omega) (by simp;omega)
    exact (assignment_frame returnAssignments (Or.inr (Or.inr (Or.inr rfl))) _ i hi hout).trans
      (copyD.trans ((assignment_frame derivativeCopyAssignments
        (Or.inr (Or.inr (Or.inl rfl))) _ i hi hout).trans
      (copyV.trans ((assignment_frame valueCopyAssignments
        (Or.inr (Or.inl rfl)) _ i hi hout).trans
      (hMiddle.indices i hi h99 h112 hout)))))
  · intro i hi
    exact (congrFun hrReturn i).trans ((hrD i (by omega)).trans
      ((congrFun hrB i).trans ((hrV i (by omega)).trans
      ((congrFun hrA i).trans (hMiddle.registers i hi)))))

end NLALocalIterationCauchyEntryTail
end

