module

public import SpectralRegularisation.Implementation.BrentKungDiscriminantResultantCallsWork
public import SpectralRegularisation.Implementation.BrentKungDiscriminantFactorFramesWork

@[expose] public section
noncomputable section
namespace NLABrentKungDiscriminantCriticalResultant
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungDiscriminantProgram NLABrentKungDiscriminantSetup
  NLABrentKungDiscriminantResultantCalls NLABrentKungDiscriminantFactorFrames
  NLABrentKungPencilReductionCritical NLAGcdPencilReduction NLACriticalResultant

/-- The first actual resultant is fed by the stored W/f/v tables derived
from original p/q. It preserves every such table below its fresh arena. -/
theorem critical_resultant_phase (backend : UniformBackend) (n psrc qsrc B : ℕ)
 (p q : Polynomial ℂ) (hp : p.Monic) (hq : q≠0) (hStrict : q.natDegree<p.natDegree)
 (initial : MachineState) (hpc : initial.pc=address backend 7 5)
 (ft : FactorTables n psrc qsrc B p q initial) :
 let f:=movingNumerator p q
 let v:=movingDenominator p q
 let W:=criticalPolynomial f v
 ∃ (g1 : Polynomial ℂ) (c1 : ℂ) (ticks : ℕ) (final : MachineState),c1≠0 ∧
 (∀ t,W.resultant (pencil f v t) W.natDegree f.natDegree=c1*g1.eval t) ∧
 execute (discriminantProgram backend 7) ticks initial=some final ∧ final.pc=address backend 7 7 ∧
 FactorTables n psrc qsrc B p q final ∧
 0<final.indices 0 ∧ final.indices 0≤W.natDegree+1 ∧ g1.degree<(final.indices 0:WithBot ℕ) ∧
 (∀ i<final.indices 0,readComplex final.memory (final.indices 16) i=g1.coeff i) ∧
 initial.indices 33108≤final.indices 16 ∧ final.indices 16+2*final.indices 0≤final.indices 17 ∧
 (∀ x,x < initial.indices 33108 ∨ final.indices 17≤x → final.memory x=initial.memory x) ∧
 (∀ i,30100 ≤ i → final.indices i=initial.indices i) ∧
 (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
 (ticks:ℝ)≤NLABrentKungGeneralRuntime.clockConstant backend*
   NLABrentKungGeneralRuntime.majorant backend
     (NLABrentKungGeneralRuntime.rateSize (initial.indices 33106) (initial.indices 33104) (initial.indices 33102) W.natDegree)+10 := by
 let f:=movingNumerator p q
 let v:=movingDenominator p q
 let W:=criticalPolynomial f v
 have hW : W≠0:=NLABrentKungPencilAlgebra.reduced_critical_nonzero p q hp.ne_zero hq hStrict
 have hV : v.natDegree<f.natDegree:=reduced_natDegree_lt p q hp.ne_zero hq hStrict
 let args:=prepared backend 7 5 6 criticalResultantAssignments initial
 have hArgsRun:=setup_execution backend 7 5 6 criticalResultantAssignments (by decide) rfl initial hpc
 have hArgsMem : args.memory=initial.memory:=prepared_memory backend 7 5 6 criticalResultantAssignments initial
 obtain ⟨hNW,hNV,hNF,hWB,hVB,hFB,hB⟩:=critical_resultant_values backend 7 initial
 obtain ⟨g1,c1,tr,final,hc1,hIdentity,hRun,hpcF,hPos,hCount,hSupport,hWords,hLower,hSpan,hm,hi,hr,ht⟩:=
   resultant_trace backend 6 7 (Or.inl ⟨rfl,rfl⟩) (initial.indices 33106) (initial.indices 33104)
     (initial.indices 33102) (initial.indices 33107) (initial.indices 33105) (initial.indices 33103)
     (initial.indices 33108) W v f hW f.natDegree le_rfl hV.le ft.wsupport ft.vsupport ft.fsupport
     ft.wspan ft.vspan ft.fspan args rfl ⟨hNW,hNV,hNF,hWB,hVB,hFB,hB⟩
     (by simpa only [hArgsMem,W,v,f,criticalPolynomial,movingNumerator,movingDenominator,stationaryFactor] using ft.wwords) (by simpa only [hArgsMem,v,movingDenominator,stationaryFactor] using ft.vwords)
     (by simpa only [hArgsMem,f,movingNumerator,stationaryFactor] using ft.fwords)
 have hArgsEnd : args.indices 33108=initial.indices 33108 :=
   prepared_index backend 7 5 6 33108 criticalResultantAssignments initial
     (by simp [criticalResultantAssignments,NLANaturalIndexCode.destination])
 have hArgsFT : FactorTables n psrc qsrc B p q args := factorTables_of_frame _ _ _ _ _ _ _ _ ft
   (fun r lo hu=>prepared_index backend 7 5 6 r criticalResultantAssignments initial
     (by simp [criticalResultantAssignments,NLANaturalIndexCode.destination];omega))
   (fun x hx=>congrFun hArgsMem x)
 have hFinalFT : FactorTables n psrc qsrc B p q final := factorTables_of_frame _ _ _ _ _ _ _ _ hArgsFT
   (fun r lo hu=>hi r (by omega))
   (fun x hx=>hm x (Or.inl (by rwa [hArgsEnd] at hx)))
 refine ⟨g1,c1,(criticalResultantAssignments.length+1)+tr,final,hc1,hIdentity,?_,hpcF,hFinalFT,
   hPos,hCount,hSupport,hWords,hLower,hSpan,?_,?_,?_,?_⟩
 · rw [execute_add,hArgsRun,Option.bind_some,hRun]
 · intro x hx;exact (hm x hx).trans (congrFun hArgsMem x)
 · intro i hiLow
   exact (hi i hiLow).trans (prepared_index backend 7 5 6 i criticalResultantAssignments initial
     (by simp [criticalResultantAssignments,NLANaturalIndexCode.destination];omega))
 · intro i hiLow
   exact (hr i hiLow).trans (congrFun (prepared_registers backend 7 5 6 criticalResultantAssignments initial) i)
 · change (((8+1)+tr:ℕ):ℝ)≤_
   push_cast;linarith only [ht]

end NLABrentKungDiscriminantCriticalResultant
