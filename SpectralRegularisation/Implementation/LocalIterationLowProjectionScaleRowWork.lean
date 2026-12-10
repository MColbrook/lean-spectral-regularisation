module

public import SpectralRegularisation.Implementation.LocalIterationLowProjectionScaleSetupWork
public import SpectralRegularisation.Implementation.LocalIterationLowProjectionScaleZeroWork

@[expose] public section

/-! One actual guarded division. Only a local nonnegative flag is used;
the whole factor caller must derive it from the stored column square.
The zero branch executes no division, and the positive branch derives
the nonzero complex divisor before calling the checked scalar kernel. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowProjectionScaleRow
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAUniformMatrixScheduler
open NLALocalIterationLowProjectionScaleProgram NLALocalIterationLowProjectionScaleData
open NLALocalIterationLowProjectionScaleSetup NLALocalIterationLowProjectionScaleZero
open NLALocalIterationMixedMomentGeometry

theorem row_correct (count norms P t : ℕ) (initial : MachineState) (hp : initial.pc=0)
    (h : Cache count norms P t initial) (hNonnegative : 0 <= initial.memory (norms+t)) :
    ∃ ticks final,execute bodyProgram ticks initial=some final ∧ Halted bodyProgram final ∧
      ticks <= 40 ∧ RowResult norms P t initial final := by
  have h0 : Cache count norms P t {initial with pc:=0}:=by exact {h with}
  let a:=ready norms P t {initial with pc:=0}
  obtain ⟨heA,hhA⟩:=setup_correct {initial with pc:=0} rfl h0
  obtain ⟨hBase,hCount,hP,hI,hFlag,hZero,hScalar⟩:=ready_values norms P t {initial with pc:=0}
  let delta:=initial.memory (norms+t)
  change a.registers 80=delta at hFlag
  change a.registers 82=0 at hZero
  have hChoice : ∃ tc c,execute choiceProgram tc {a with pc:=0}=some c ∧ Halted choiceProgram c ∧
      tc <= 27 ∧ RowResult norms P t initial c := by
    by_cases hPos : 0 < delta
    · have hNe : (delta : ℂ)≠0 := by exact_mod_cast (ne_of_gt hPos)
      obtain ⟨v,heV,hhV,_,hv⟩:=NLAVectorRawScale.scaleProgram_correct 1 (P+2*t) (delta:ℂ)
        {a with pc:=0} rfl hBase hCount hScalar (Or.inr hNe)
      have hLT : ({a with pc:=0}:MachineState).registers 82 <
          ({a with pc:=0}:MachineState).registers 80 := by
        change a.registers 82 < a.registers 80
        simpa only [hZero,hFlag] using hPos
      have he:=NLALocalIterationLowNumeratorRealChoice.execute_true 82 80
        NLAComplexPolynomialScale.scaleProgram zeroProgram {a with pc:=0} v rfl hLT 25 heV hhV
      let c:={v with pc:=NLALocalIterationLowNumeratorRealChoice.size NLAComplexPolynomialScale.scaleProgram zeroProgram}
      have hR : RowResult norms P t initial c := by
        refine ⟨?_,?_,?_,?_,?_⟩
        · have hw:=hv.words 0 (by decide)
          change readComplex v.memory (P+2*t) 0=
            readComplex initial.memory (P+2*t) 0/(delta:ℂ) at hw
          simpa only [complex_slot] using hw
        · intro x hx
          exact hv.memory x (by simpa only [Nat.mul_one] using hx)
        · intro i hi
          exact (hv.indices i (by unfold Protected at hi;omega)).trans
            (ready_protected norms P t {initial with pc:=0} i hi)
        · intro i hi
          exact (hv.indices i (by unfold Outside at hi;omega)).trans
            (ready_outside norms P t {initial with pc:=0} i hi)
        · intro i hi
          exact (hv.registers i (by omega)).trans (ready_reals norms P t {initial with pc:=0} i hi)
      exact ⟨27,c,he,NLALocalIterationLowNumeratorRealChoice.code_halted 82 80
        NLAComplexPolynomialScale.scaleProgram zeroProgram c rfl,by decide,hR⟩
    · have hz : delta=0:=le_antisymm (le_of_not_gt hPos) hNonnegative
      obtain ⟨v,heV,hhV,hwV,hmV,hiV,hrV⟩:=zero_correct P t {a with pc:=0} rfl hP hI hZero
      have hLT : ¬({a with pc:=0}:MachineState).registers 82 <
          ({a with pc:=0}:MachineState).registers 80 := by
        change ¬a.registers 82 < a.registers 80
        simpa only [hZero,hFlag] using hPos
      have he:=NLALocalIterationLowNumeratorRealChoice.execute_false 82 80
        NLAComplexPolynomialScale.scaleProgram zeroProgram {a with pc:=0} v rfl hLT 2 heV hhV
      let c:={v with pc:=NLALocalIterationLowNumeratorRealChoice.size NLAComplexPolynomialScale.scaleProgram zeroProgram}
      have hR : RowResult norms P t initial c := by
        refine ⟨?_,?_,?_,?_,?_⟩
        · change readComplex v.memory P t=readComplex initial.memory P t/(delta:ℂ)
          simpa only [hz,Complex.ofReal_zero,div_zero] using hwV
        · intro x hx
          exact hmV x hx
        · intro i hi
          exact (congrFun hiV i).trans (ready_protected norms P t {initial with pc:=0} i hi)
        · intro i hi
          exact (congrFun hiV i).trans (ready_outside norms P t {initial with pc:=0} i hi)
        · intro i hi
          exact (congrFun hrV i).trans (ready_reals norms P t {initial with pc:=0} i hi)
      exact ⟨4,c,he,NLALocalIterationLowNumeratorRealChoice.code_halted 82 80
        NLAComplexPolynomialScale.scaleProgram zeroProgram c rfl,by decide,hR⟩
  obtain ⟨tc,c,heC,hhC,htC,hR⟩:=hChoice
  let ticks:=10+1+(tc+1+0)
  have hTrace : ChainExecution bodySources initial ticks c:=
    .cons _ _ initial a c 10 _ heA hhA (.cons _ [] a c c tc 0 heC hhC (.nil c))
  refine ⟨ticks,{c with pc:=bodySize},body_chain_executes initial c ticks hp hTrace,
    body_halted _ rfl,?_,?_⟩
  · dsimp [ticks]
    omega
  · exact {hR with}

end NLALocalIterationLowProjectionScaleRow
end
