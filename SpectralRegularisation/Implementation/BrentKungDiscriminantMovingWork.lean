module

public import SpectralRegularisation.Implementation.BrentKungDiscriminantFinalProductWork
public import SpectralRegularisation.Implementation.BrentKungDiscriminantAlgebraWork

@[expose] public section
noncomputable section
set_option maxRecDepth 10000
namespace NLABrentKungDiscriminantMoving
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungDiscriminantProgram NLABrentKungDiscriminantProductLayout
  NLABrentKungPencilReductionCritical NLAGcdPencilReduction NLACriticalResultant

def resultantCost (backend : UniformBackend) (p q : Polynomial ℂ) (s : MachineState) : ℝ :=
 NLABrentKungGeneralRuntime.clockConstant backend*
   NLABrentKungGeneralRuntime.majorant backend
     (NLABrentKungGeneralRuntime.rateSize (s.indices 33106) (s.indices 33104) (s.indices 33102)
       (criticalPolynomial (movingNumerator p q) (movingDenominator p q)).natDegree)+
 NLABrentKungGeneralRuntime.clockConstant backend*
   NLABrentKungGeneralRuntime.majorant backend
     (NLABrentKungGeneralRuntime.rateSize (s.indices 33100) (s.indices 33104) (s.indices 33102)
       (stationaryFactor p q).natDegree)

/-- The moving branch executes both genuine resultants, computes their square
and product, and derives the original-pencil discriminant identity. All local
table and scale witnesses are produced by this same fixed program. -/
theorem moving_phase (backend : UniformBackend) (n psrc qsrc B : ℕ) (p q : Polynomial ℂ)
 (hp : p.Monic) (hsep : p.Separable) (hq : q≠0) (hStrict : q.natDegree<p.natDegree)
 (initial : MachineState) (hpc : initial.pc=address backend 7 5)
 (ft : FactorTables n psrc qsrc B p q initial) :
 ∃ (g : Polynomial ℂ) (c : ℂ) (count ticks : ℕ) (final : MachineState),c≠0 ∧
 0<count ∧ count≤2*p.natDegree+2 ∧
 (∀ t,(p-C t*q).discr=c*g.eval t) ∧
 execute (discriminantProgram backend 7) ticks initial=some final ∧ final.pc=address backend 7 20 ∧ Halted (discriminantProgram backend 7) final ∧
 final.indices 0=2*count-1 ∧ initial.indices 33108≤final.indices 16 ∧
 final.indices 16+2*final.indices 0≤final.indices 17 ∧
 g.degree<((2*count-1:ℕ):WithBot ℕ) ∧
 (∀ i<2*count-1,readComplex final.memory (final.indices 16) i=g.coeff i) ∧
 g.eval 0≠0 ∧ g.natDegree≤2*p.natDegree-2 ∧
 (∀ x,x < initial.indices 33108 ∨ final.indices 17≤x → final.memory x=initial.memory x) ∧
 (∀ r,34532≤r → final.indices r=initial.indices r) ∧
 (∀ r,70≤r → final.registers r=initial.registers r) ∧
 (ticks:ℝ)≤resultantCost backend p q initial+2*(NLAToomRootExecution.rootClock 128 count:ℕ)+57*(count:ℝ)+190 := by
 let f:=movingNumerator p q
 let v:=movingDenominator p q
 let W:=criticalPolynomial f v
 let h:=stationaryFactor p q
 obtain ⟨g1,c1,t1,first,hc1,hR1,he1,hpc1,ft1,hPos1,hN1,hSupp1,hWords1,hLo1,hSpan1,hm1,hi1,hr1,ht1⟩:=
   NLABrentKungDiscriminantCriticalResultant.critical_resultant_phase backend n psrc qsrc B p q hp hq hStrict initial hpc ft
 have hLo1' : first.indices 33108≤first.indices 16 := by rw [hi1 33108 (by decide)];exact hLo1
 obtain ⟨g2,c2,t2,second,hc2,hR2,he2,hpc2,ft2,hCacheA,hCacheAP,hCacheAE,hAWords,hPos2,hN2,hSupp2,hWords2,hLo2,hSpan2,hm2,hi2,hr2,ht2⟩:=
   NLABrentKungDiscriminantStationaryResultant.stationary_resultant_phase backend n psrc qsrc B p q hp hq hStrict
     g1 first hpc1 ft1 hWords1 hLo1' hSpan1
 let a:=first.indices 0
 let b:=second.indices 0
 let abase:=first.indices 16
 let bbase:=second.indices 16
 let base:=second.indices 17
 let count:=paddingCount a b
 have hCount : 0<count := by dsimp [count,paddingCount];omega
 have hGrow1 : initial.indices 33108≤first.indices 17 := by omega
 have hGrow2 : first.indices 17≤second.indices 17 := by omega
 have hABefore : abase+2*a≤base := by dsimp [abase,a,base];omega
 have hBBefore : bbase+2*b≤base:=hSpan2
 have hAWords' : ∀ i<a,readComplex second.memory abase i=g1.coeff i := by
   simpa only [hCacheA,hCacheAP] using hAWords
 obtain ⟨ts,squared,heS,hpcS,hLayout,hSquareWords,hSquareSupport,hRetainA,hmS,hiS,hrS,htS⟩:=
   NLABrentKungDiscriminantSquare.square_phase backend a b abase bbase base g1 g2 hSupp2 hABefore hBBefore
     second hpc2 hCacheA hCacheAP rfl rfl rfl hAWords' hWords2
 obtain ⟨tf,final,heF,hpcF,hhF,hCountF,hOutF,hEndF,hWordsF,hSupportF,hmF,hiF,hrF,htF⟩:=
   NLABrentKungDiscriminantFinalProduct.final_product_phase backend a b abase bbase base g1 g2 hSupp1
     hSquareSupport hABefore squared hpcS hLayout hRetainA
     (fun i hi=>hSquareWords i (by omega))
 obtain ⟨c,hc,hIdentity⟩:=NLABrentKungDiscriminantAlgebra.original_scale_from_resultants p q g1 g2
   hp hsep hq hStrict c1 c2 hc1 hc2 hR1 hR2
 have hNonzero:=NLABrentKungDiscriminantAlgebra.scaled_discriminant_nonzero p q (g1*g2^2) hp hsep c hIdentity
 have hSharp:=NLABrentKungDiscriminantAlgebra.scaled_discriminant_degree p q (g1*g2^2) hp hsep hStrict c hc hIdentity
 have hReduced : v.natDegree<f.natDegree:=reduced_natDegree_lt p q hp.ne_zero hq hStrict
 have hCapacity : count≤2*p.natDegree+2 :=
   NLABrentKungDiscriminantAlgebra.product_capacity_bound p.natDegree h.natDegree f.natDegree W.natDegree a b
     (NLAParameterDiscriminantDegree.stationary_moving_natDegree p q hp.ne_zero)
     (by omega)
     (NLAParameterDiscriminantDegree.criticalPolynomial_natDegree f v hReduced) hN1 hN2
 have hFinalCount : final.indices 0=2*count-1:=hCountF
 have hFinalOut : final.indices 16=squareEnd 7 count base+2*count:=hOutF
 have hFinalEnd : final.indices 17=productEnd 7 count base:=hEndF
 have hSqGrow : base≤squareEnd 7 count base := by dsimp [squareEnd];omega
 have hFinalGrow : squareEnd 7 count base≤final.indices 17 := by rw [hFinalEnd];dsimp [productEnd];omega
 have hOriginalBefore : initial.indices 33108≤base:=hGrow1.trans hGrow2
 have hWholeGrow : second.indices 17≤final.indices 17:=hSqGrow.trans hFinalGrow
 have hFinalSpan : final.indices 16+2*final.indices 0≤final.indices 17 := by
   rw [hFinalOut,hFinalCount,hFinalEnd];dsimp [productEnd];omega
 have hMem : ∀ x,x < initial.indices 33108 ∨ final.indices 17≤x → final.memory x=initial.memory x := by
   intro x hx
   have hW1 : x < initial.indices 33108 ∨ first.indices 17≤x := by
     rcases hx with h|h
     · exact Or.inl h
     · exact Or.inr (by omega)
   have hW2 : x<first.indices 17 ∨ second.indices 17≤x := by
     rcases hx with h|h
     · exact Or.inl (by omega)
     · exact Or.inr (by omega)
   have hWS : x<base ∨ squareEnd 7 count base≤x := by
     rcases hx with h|h
     · exact Or.inl (by omega)
     · exact Or.inr (by omega)
   have hWF : x<base ∨ productEnd 7 count base≤x := by
     rcases hx with h|h
     · exact Or.inl (by omega)
     · exact Or.inr (by rwa [hFinalEnd] at h)
   exact (hmF x hWF).trans ((hmS x hWS).trans ((hm2 x hW2).trans (hm1 x hW1)))
 have ht2' : (t2:ℝ)≤NLABrentKungGeneralRuntime.clockConstant backend*
   NLABrentKungGeneralRuntime.majorant backend
     (NLABrentKungGeneralRuntime.rateSize (initial.indices 33100) (initial.indices 33104) (initial.indices 33102) h.natDegree)+20 := by
   simpa only [hi1 33100 (by decide),hi1 33104 (by decide),hi1 33102 (by decide)] using ht2
 have htS' : (ts:ℝ)≤(NLAToomRootExecution.rootClock 128 count:ℕ)+19*(count:ℝ)+70 := by exact_mod_cast htS
 have htF' : (tf:ℝ)≤(NLAToomRootExecution.rootClock 128 count:ℕ)+38*(count:ℝ)+90 := by exact_mod_cast htF
 refine ⟨g1*g2^2,c,count,t1+t2+ts+tf,final,hc,hCount,hCapacity,hIdentity,?_,hpcF,hhF,hFinalCount,?_,hFinalSpan,
   hSupportF,hWordsF,hNonzero.1,hSharp,hMem,?_,?_,?_⟩
 · rw [execute_add,execute_add,execute_add,he1,Option.bind_some,he2,Option.bind_some,heS,Option.bind_some,heF]
 · rw [hFinalOut]
   exact (hOriginalBefore.trans hSqGrow).trans (Nat.le_add_right _ _)
 · intro r hr
   exact (hiF r hr).trans ((hiS r hr).trans ((hi2 r hr).trans (hi1 r (by omega))))
 · intro r hr
   exact (hrF r hr).trans ((hrS r hr).trans ((hr2 r hr).trans (hr1 r hr)))
 · change ((t1+t2+ts+tf:ℕ):ℝ)≤resultantCost backend p q initial+
     2*(NLAToomRootExecution.rootClock 128 count:ℕ)+57*(count:ℝ)+190
   dsimp only [resultantCost]
   push_cast
   linarith only [ht1,ht2',htS',htF']

end NLABrentKungDiscriminantMoving
