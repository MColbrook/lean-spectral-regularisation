module

public import SpectralRegularisation.Implementation.BrentKungDiscriminantCriticalResultantWork

@[expose] public section
noncomputable section
namespace NLABrentKungDiscriminantStationaryResultant
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungDiscriminantProgram NLABrentKungDiscriminantSetup
  NLABrentKungDiscriminantResultantCalls NLABrentKungDiscriminantFactorFrames
  NLABrentKungPencilReductionCritical NLAGcdPencilReduction

/-- The second actual resultant uses the stored stationary gcd and preserves
the complete first resultant array by allocating above its returned front. -/
theorem stationary_resultant_phase (backend : UniformBackend) (n psrc qsrc B : ℕ)
 (p q : Polynomial ℂ) (hp : p.Monic) (hq : q≠0) (hStrict : q.natDegree<p.natDegree)
 (g1 : Polynomial ℂ) (initial : MachineState) (hpc : initial.pc=address backend 7 7)
 (ft : FactorTables n psrc qsrc B p q initial)
 (hG1Words : ∀ i < initial.indices 0,readComplex initial.memory (initial.indices 16) i=g1.coeff i)
 (hG1Lower : initial.indices 33108≤ initial.indices 16)
 (hG1Span : initial.indices 16+2*initial.indices 0≤ initial.indices 17) :
 let f:=movingNumerator p q
 let v:=movingDenominator p q
 let h:=stationaryFactor p q
 ∃ (g2 : Polynomial ℂ) (c2 : ℂ) (ticks : ℕ) (final : MachineState),c2≠0 ∧
 (∀ t,h.resultant (f-C t*v) h.natDegree f.natDegree=c2*g2.eval t) ∧
 execute (discriminantProgram backend 7) ticks initial=some final ∧ final.pc=address backend 7 9 ∧
 FactorTables n psrc qsrc B p q final ∧
 final.indices 34510=initial.indices 0 ∧ final.indices 34511=initial.indices 16 ∧
 final.indices 34512=initial.indices 17 ∧
 (∀ i<final.indices 34510,readComplex final.memory (final.indices 34511) i=g1.coeff i) ∧
 0<final.indices 0 ∧ final.indices 0≤h.natDegree+1 ∧ g2.degree<(final.indices 0:WithBot ℕ) ∧
 (∀ i<final.indices 0,readComplex final.memory (final.indices 16) i=g2.coeff i) ∧
 initial.indices 17≤final.indices 16 ∧ final.indices 16+2*final.indices 0≤final.indices 17 ∧
 (∀ x,x < initial.indices 17 ∨ final.indices 17≤x → final.memory x=initial.memory x) ∧
 (∀ i,34532≤ i → final.indices i=initial.indices i) ∧
 (∀ i,70≤ i → final.registers i=initial.registers i) ∧
 (ticks:ℝ)≤NLABrentKungGeneralRuntime.clockConstant backend*
   NLABrentKungGeneralRuntime.majorant backend
     (NLABrentKungGeneralRuntime.rateSize (initial.indices 33100) (initial.indices 33104) (initial.indices 33102) h.natDegree)+20 := by
 let f:=movingNumerator p q
 let v:=movingDenominator p q
 let h:=stationaryFactor p q
 have hH : h≠0 := ft.hmonic.ne_zero
 have hV : v.natDegree<f.natDegree:=reduced_natDegree_lt p q hp.ne_zero hq hStrict
 have hFront : initial.indices 33108≤ initial.indices 17 := by omega
 let args:=prepared backend 7 7 8 stationaryResultantAssignments initial
 have hArgsRun:=setup_execution backend 7 7 8 stationaryResultantAssignments (by decide) rfl initial hpc
 have hArgsMem : args.memory=initial.memory:=prepared_memory backend 7 7 8 stationaryResultantAssignments initial
 obtain ⟨hGC,hGB,hGE,hNW,hNV,hNF,hWB,hVB,hFB,hB⟩:=stationary_resultant_values backend 7 initial
 have hHS : h.degree<(initial.indices 33100:WithBot ℕ) := by
   rw [ft.hcount]
   exact (natDegree_lt_iff_degree_lt hH).mp (Nat.lt_succ_self _)
 obtain ⟨g2,c2,tr,final,hc2,hIdentity,hRun,hpcF,hPos,hCount,hSupport,hWords,hLower,hSpan,hm,hi,hr,ht⟩:=
   resultant_trace backend 8 9 (Or.inr ⟨rfl,rfl⟩) (initial.indices 33100) (initial.indices 33104)
     (initial.indices 33102) (initial.indices 33101) (initial.indices 33105) (initial.indices 33103)
     (initial.indices 17) h v f hH f.natDegree le_rfl hV.le hHS ft.vsupport ft.fsupport
     (by simpa only [ft.hcount] using ft.hspan.trans hFront) (ft.vspan.trans hFront) (ft.fspan.trans hFront)
     args rfl ⟨hNW,hNV,hNF,hWB,hVB,hFB,hB⟩
     (by simpa only [hArgsMem,h,stationaryFactor,ft.hcount] using ft.hwords)
     (by simpa only [hArgsMem,v,movingDenominator,stationaryFactor] using ft.vwords)
     (by simpa only [hArgsMem,f,movingNumerator,stationaryFactor] using ft.fwords)
 have hCache (r : ℕ) (lo : 33000≤r) (hu : r≤33120) : args.indices r=initial.indices r :=
   prepared_index backend 7 7 8 r stationaryResultantAssignments initial
     (by simp [stationaryResultantAssignments,NLANaturalIndexCode.destination];omega)
 have hArgsFT : FactorTables n psrc qsrc B p q args := factorTables_of_frame _ _ _ _ _ _ _ _ ft
   hCache (fun x hx=>congrFun hArgsMem x)
 have hFinalFT : FactorTables n psrc qsrc B p q final := factorTables_of_frame _ _ _ _ _ _ _ _ hArgsFT
   (fun r lo hu=>hi r (by omega))
   (fun x hx=>hm x (Or.inl (by rw [hCache 33108 (by decide) (by decide)] at hx;omega)))
 have hFinalGC : final.indices 34510=initial.indices 0 := (hi _ (by decide)).trans hGC
 have hFinalGB : final.indices 34511=initial.indices 16 := (hi _ (by decide)).trans hGB
 have hFinalGE : final.indices 34512=initial.indices 17 := (hi _ (by decide)).trans hGE
 refine ⟨g2,c2,(stationaryResultantAssignments.length+1)+tr,final,hc2,hIdentity,?_,hpcF,hFinalFT,
   hFinalGC,hFinalGB,hFinalGE,?_,hPos,hCount,hSupport,hWords,hLower,hSpan,?_,?_,?_,?_⟩
 · rw [execute_add,hArgsRun,Option.bind_some,hRun]
 · intro i hiG
   rw [hFinalGB]
   have hI : i < initial.indices 0 := by rwa [hFinalGC] at hiG
   have h0:=hm (initial.indices 16+2*i) (Or.inl (by omega))
   have h1:=hm (initial.indices 16+2*i+1) (Or.inl (by omega))
   exact (NLAPolynomialPadCopy.readComplex_congr (initial.indices 16) i h0 h1).trans
     (by simpa only [hArgsMem] using hG1Words i hI)
 · intro x hx;exact (hm x hx).trans (congrFun hArgsMem x)
 · intro i hiLow
   exact (hi i (by omega)).trans (prepared_index backend 7 7 8 i stationaryResultantAssignments initial
     (by simp [stationaryResultantAssignments,NLANaturalIndexCode.destination];omega))
 · intro i hiLow
   exact (hr i hiLow).trans (congrFun (prepared_registers backend 7 7 8 stationaryResultantAssignments initial) i)
 · change (((11+1)+tr:ℕ):ℝ)≤_
   push_cast;linarith only [ht]

end NLABrentKungDiscriminantStationaryResultant
