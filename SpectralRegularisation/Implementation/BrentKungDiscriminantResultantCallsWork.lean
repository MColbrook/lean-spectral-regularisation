module

public import SpectralRegularisation.Implementation.BrentKungDiscriminantReductionWork

@[expose] public section
noncomputable section
namespace NLABrentKungDiscriminantResultantCalls
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungDiscriminantProgram

/-- Either concrete resultant call in the fixed full discriminant controller.
The local raw-array promises are established from the executed reduction at
the whole endpoint; no resultant coefficients, inverse or scale are inputs. -/
theorem resultant_trace (backend : UniformBackend) (b next : ℕ)
 (hLocation : b=6 ∧ next=7 ∨ b=8 ∧ next=9)
 (NW NV NF wbase vbase fbase B : ℕ) (W v f : Polynomial ℂ) (hW : W≠0)
 (n : ℕ) (hfNominal : f.natDegree≤n) (hvNominal : v.natDegree≤n)
 (hWSupport : W.degree<(NW:WithBot ℕ)) (hVSupport : v.degree<(NV:WithBot ℕ))
 (hFSupport : f.degree<(NF:WithBot ℕ))
 (hWBefore : wbase+2*NW≤B) (hVBefore : vbase+2*NV≤B) (hFBefore : fbase+2*NF≤B)
 (initial : MachineState) (hpc : initial.pc=address backend 7 b)
 (hInput : NLABrentKungGeneralSetup.Inputs NW NV NF wbase vbase fbase B initial)
 (hWWords : ∀ i<NW,readComplex initial.memory wbase i=W.coeff i)
 (hVWords : ∀ i<NV,readComplex initial.memory vbase i=v.coeff i)
 (hFWords : ∀ i<NF,readComplex initial.memory fbase i=f.coeff i) :
 ∃ (g : Polynomial ℂ) (cScale : ℂ) (ticks : ℕ) (final : MachineState),cScale≠0 ∧
 (∀ t,W.resultant (f-C t*v) W.natDegree n=cScale*g.eval t) ∧
 execute (discriminantProgram backend 7) ticks initial=some final ∧ final.pc=address backend 7 next ∧
 0<final.indices 0 ∧ final.indices 0≤W.natDegree+1 ∧ g.degree<(final.indices 0:WithBot ℕ) ∧
 (∀ i<final.indices 0,readComplex final.memory (final.indices 16) i=g.coeff i) ∧
 B≤final.indices 16 ∧ final.indices 16+2*final.indices 0≤final.indices 17 ∧
 (∀ x,x<B ∨ final.indices 17≤x → final.memory x=initial.memory x) ∧
 (∀ i,30100 ≤ i → final.indices i=initial.indices i) ∧
 (∀ i,70 ≤ i → final.registers i=initial.registers i) ∧
 (ticks:ℝ)≤NLABrentKungGeneralRuntime.clockConstant backend*
   NLABrentKungGeneralRuntime.majorant backend (NLABrentKungGeneralRuntime.rateSize NW NV NF W.natDegree)+1 := by
 obtain ⟨g,c,tr,result,hc,hIdentity,he,hh,hp,hPos,hCount,hSupport,hWords,hLower,hSpan,hm,hi,hr,ht⟩:=
   NLABrentKungResultantExecution.resultantProgram_seven_correct backend NW NV NF wbase vbase fbase B
     W v f hW n hfNominal hvNominal hWSupport hVSupport hFSupport hWBefore hVBefore hFBefore
     {initial with pc:=0} rfl
     ⟨hInput.modulus_count,hInput.denominator_count,hInput.numerator_count,hInput.modulus,
       hInput.denominator,hInput.numerator,hInput.arena⟩ hWWords hVWords hFWords
 refine ⟨g,c,tr+1,callResult backend 7 b next result,hc,hIdentity,
   execute_call backend 7 b next (NLABrentKungGeneralProgram.generalProgram backend 7)
     (by rcases hLocation with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
     (by rcases hLocation with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl)
     initial result hpc tr he hh,rfl,hPos,hCount,hSupport,hWords,hLower,hSpan,hm,hi,hr,?_⟩
 push_cast;linarith

end NLABrentKungDiscriminantResultantCalls
