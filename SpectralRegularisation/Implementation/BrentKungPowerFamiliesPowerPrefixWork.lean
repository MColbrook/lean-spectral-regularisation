module

public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesGiantCallWork
public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesMemoryWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerFamiliesPowerPrefix
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLABrentKungPowerFamiliesProgram NLABrentKungPowerFamiliesSetup NLABrentKungPowerFamiliesLayout
  NLABrentKungPowerFamiliesArguments NLABrentKungPowerFamiliesGeometry NLABrentKungPowerFamiliesMemory

theorem power_prefix_correct (radix e source mbase B : ℕ) (hRadix : 2≤radix) (he : 0<e)
    (hSource : source+2*e≤B) (hModulus : mbase+2*(e+1)≤B)
    (p M : Polynomial ℂ) (hM : M.Monic) (hDegree : M.natDegree=e)
    (hp : p.degree<(e : WithBot ℕ)) (initial : MachineState) (hpc : initial.pc=0)
    (hE : initial.indices 10000=e) (hSourceInput : initial.indices 10001=source)
    (hMInput : initial.indices 10002=mbase) (hBInput : initial.indices 10003=B)
    (hPWords : ∀ i<e,readComplex initial.memory source i=p.coeff i)
    (hMWords : ∀ i<e+1,readComplex initial.memory mbase i=M.coeff i) :
    ∃ ticks final,execute (familiesProgram radix) ticks initial=some final ∧
      final.pc=address radix 6 ∧
      ticks≤4*Nat.clog 4 (e+1)+NLABrentKungPowerTableProgram.tableClock radix e (side e)+
        NLABrentKungPowerTableProgram.tableClock radix e (side e-1)+43 ∧
      CacheValues e source mbase B final ∧ e<side e*side e ∧
      side e*side e≤4*max 1 e ∧
      (∀ r<side e+1,∀ i<e,readComplex final.memory
        (NLABrentKungPowerTableData.rowBase e (babyBase e B) r) i=
        (NLABrentKungPowerTableAlgebra.powerResidue M p r).coeff i) ∧
      (∀ r<side e,∀ i<e,readComplex final.memory
        (NLABrentKungPowerTableData.rowBase e (giantBase e B) r) i=
        (NLABrentKungPowerTableAlgebra.powerResidue M
          (NLABrentKungPowerTableAlgebra.powerResidue M p (side e)) r).coeff i) ∧
      (∀ i<e,readComplex final.memory source i=p.coeff i) ∧
      (∀ i<e+1,readComplex final.memory mbase i=M.coeff i) ∧
      (∀ x,x<B ∨ workspaceEnd radix e B≤x → final.memory x=initial.memory x) ∧
      (∀ r,10052≤r → final.indices r=initial.indices r) ∧
      (∀ r,32≤r → final.registers r=initial.registers r) := by
  obtain ⟨ready,hReadyRun,hReadyPc,hReadyCache,h0,h1,h2,h3,h4,h5,hStrict,hPositive,hUpper,
      hReadyMemory,hReadyReals,hReadyIndices⟩ :=
    NLABrentKungPowerFamiliesInitialization.initialization_trace radix e source mbase B initial hpc
      hE hSourceInput hMInput hBInput
  obtain ⟨tb,baby,hBabyRun,hBabyPc,hBabyClock,hBabyCache,hBabyWords,hSourceWords,hModulusWords,
      hBabyMemory,hBabyIndices,hBabyReals⟩ :=
    NLABrentKungPowerFamiliesBabyCall.baby_call_correct radix e source mbase B hRadix he hSource hModulus
      p M hM hDegree hp ready hReadyPc hReadyCache ⟨h0,h1,h2,h3,h4,h5⟩
      (by simpa only [hReadyMemory] using hPWords) (by simpa only [hReadyMemory] using hMWords)
  let args := prepared radix 4 5 giantAssignments baby
  have hArgsRun : execute (familiesProgram radix) 8 baby=some args :=
    setup_execution radix 4 5 giantAssignments (by decide) rfl baby hBabyPc
  have hArgsMemory : args.memory=baby.memory := prepared_memory _ _ _ _ _
  have hArgsCache : CacheValues e source mbase B args := prepared_cache radix 4 5 e source mbase B
    giantAssignments baby hBabyCache (by intro r hr hu;simp [giantAssignments,destination];omega)
  have hGenerator : ∀ i<e,readComplex args.memory (giantGeneratorBase e B) i=
      (NLABrentKungPowerTableAlgebra.powerResidue M p (side e)).coeff i := by
    intro i hi
    rw [hArgsMemory,generator_is_last_baby_row]
    exact hBabyWords (side e) (by omega) i hi
  obtain ⟨tg,final,hGiantRun,hGiantPc,hGiantClock,hGiantCache,hGiantWords,hFinalModulus,
      hGiantMemory,hGiantIndices,hGiantReals⟩ :=
    NLABrentKungPowerFamiliesGiantCall.giant_call_correct radix e source mbase B hRadix he hModulus
      p M hM hDegree args rfl hArgsCache (giant_values radix e source mbase B baby hBabyCache)
      hGenerator (by simpa only [hArgsMemory] using hModulusWords)
  have hBelow (x : ℕ) (hx : x<giantBase e B) : final.memory x=baby.memory x :=
    (hGiantMemory x (Or.inl hx)).trans (congrFun hArgsMemory x)
  have hFull : execute (familiesProgram radix)
      (4*Nat.clog 4 (e+1)+33+tb+8+tg) initial=some final := by
    rw [execute_add,execute_add,execute_add,hReadyRun,Option.bind_some,hBabyRun,Option.bind_some,
      hArgsRun,Option.bind_some,hGiantRun]
  refine ⟨_,final,hFull,hGiantPc,by omega,hGiantCache,hStrict,hUpper,?_,hGiantWords,?_,hFinalModulus,?_,?_,?_⟩
  · intro r hr i hi
    have hWord := baby_word_before_giant e B r i hr hi
    rw [NLAPolynomialPadCopy.readComplex_congr _ _ (hBelow _ (by omega)) (hBelow _ hWord)]
    exact hBabyWords r hr i hi
  · intro i hi
    rw [readComplex_before source e (giantBase e B) i (by have := (base_chain e B).1;omega) hi hBelow]
    exact hSourceWords i hi
  · intro x hx
    have hFrame := hGiantMemory x (hx.imp (by intro h;have := (base_chain e B).1;omega) id)
    exact hFrame.trans ((congrFun hArgsMemory x).trans ((hBabyMemory x hx).trans (congrFun hReadyMemory x)))
  · intro r hr
    exact (hGiantIndices r (by omega)).trans
      ((prepared_index radix 4 5 r giantAssignments baby (by simp [giantAssignments,destination];omega)).trans
        ((hBabyIndices r (by omega)).trans (hReadyIndices r hr)))
  · intro r hr
    exact (hGiantReals r hr).trans ((congrFun (prepared_registers radix 4 5 giantAssignments baby) r).trans
      ((hBabyReals r hr).trans (congrFun hReadyReals r)))

end NLABrentKungPowerFamiliesPowerPrefix
