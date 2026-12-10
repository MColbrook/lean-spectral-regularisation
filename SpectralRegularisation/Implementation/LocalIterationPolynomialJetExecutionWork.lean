module

public import SpectralRegularisation.Implementation.LocalIterationPolynomialJetMetadataWork

@[expose] public section

/-! Actual stored-polynomial value/derivative evaluation at arbitrary stored
queries. Differentiation and both multipoint calls execute; their traces,
scratch frontiers and all output values are constructed internally. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationPolynomialJetExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLAUniformMatrixScheduler NLALocalIterationPolynomialJetProgram
  NLALocalIterationPolynomialJetMetadata

structure Result (N m B : ℕ) (p : Polynomial ℂ) (queries : ℕ → ℂ)
    (initial final : MachineState) : Prop where
  count : final.indices 0=m
  value_pointer : final.indices 15=valueBase N m B
  derivative_pointer : final.indices 16=derivativeBase N m B
  frontier : final.indices 17=finalEnd N m B
  values : ∀ j<m,readComplex final.memory (valueBase N m B) j=p.eval (queries j)
  derivatives : ∀ j<m,readComplex final.memory (derivativeBase N m B) j=p.derivative.eval (queries j)
  memory : ∀ x,x<B ∨ finalEnd N m B ≤ x → final.memory x=initial.memory x
  indices : ∀ i,2700 ≤ i → (i < 99000 ∨ 99100 ≤ i) → final.indices i=initial.indices i
  registers : ∀ i,32 ≤ i → final.registers i=initial.registers i

theorem setup_index_frame (args : List Assignment) (s : MachineState)
    (hArgs : args=cacheAssignments ∨ args=firstAssignments ∨
      args=secondAssignments ∨ args=returnAssignments) :
    ∀ i,2700 ≤ i → (i < 99000 ∨ 99100 ≤ i) → (run args s).indices i=s.indices i := by
  intro i hi hout
  apply run_index_outside
  rcases hArgs with rfl|rfl|rfl|rfl <;>
    simp [cacheAssignments,firstAssignments,secondAssignments,returnAssignments,destination] <;> omega

theorem jetProgram_correct (N m psrc qsrc B : ℕ) (p : Polynomial ℂ) (queries : ℕ → ℂ)
    (hDegree : p.degree < (N:WithBot ℕ))
    (hPBefore : psrc+2*N ≤ B) (hQBefore : qsrc+2*m ≤ B)
    (initial : MachineState) (hpc : initial.pc=0)
    (hN : initial.indices 0=N) (hM : initial.indices 1=m)
    (hP : initial.indices 15=psrc) (hQ : initial.indices 16=qsrc)
    (hB : initial.indices 17=B)
    (hPWords : ∀ i<N,readComplex initial.memory psrc i=p.coeff i)
    (hQWords : ∀ j<m,readComplex initial.memory qsrc j=queries j) :
    ∃ ticks final,execute jetProgram ticks initial=some final ∧ Halted jetProgram final ∧
      final.pc=size ∧ ticks ≤ clock N m ∧ Result N m B p queries initial final := by
  let u:=run cacheAssignments {initial with pc:=0}
  obtain ⟨heU,hhU,hpU⟩:=program_correct cacheAssignments {initial with pc:=0} rfl
  have hu:=cache_values {initial with pc:=0}
  have cU : Cache N m psrc qsrc B u := by simpa only [hN,hM,hP,hQ,hB] using hu.1
  have hmU : u.memory=initial.memory:=run_memory _ _
  obtain ⟨hdDegree,td,d,heD,hhD,hpD,htD,hnD,hdWords,hmD,hiD,hrD⟩:=
    NLAPolynomialDerivativeProgram.derivativeProgram_polynomial_correct N psrc B p hDegree
      (Or.inl hPBefore) {u with pc:=0} rfl
      (hu.2.1.trans hN) (hu.2.2.1.trans hP) (hu.2.2.2.trans hB)
      (by simpa only [hmU] using hPWords)
  have cD : Cache N m psrc qsrc B d:=cU.transfer (fun i hi=>hiD i (by omega))
  have hLowD : ∀ x,x<B → d.memory x=initial.memory x :=
    fun x hx=>(hmD x (Or.inl hx)).trans (congrFun hmU x)
  let v:=run firstAssignments {d with pc:=0}
  obtain ⟨cv,hv0,hv1,hv15,hv16,hv17⟩:=
    first_values (s:={d with pc:=0}) (cD.transfer (fun _ _=>rfl))
  obtain ⟨heV,hhV,hpV⟩:=program_correct firstAssignments {d with pc:=0} rfl
  have hmV : v.memory=d.memory:=run_memory _ _
  have hPWordsV : ∀ i<N,readComplex v.memory psrc i=p.coeff i := by
    intro i hi
    rw [hmV]
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame initial.memory d.memory
      psrc N B hLowD hPBefore i hi).trans (hPWords i hi)
  have hQWordsV : ∀ j<m,readComplex v.memory qsrc j=queries j := by
    intro j hj
    rw [hmV]
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame initial.memory d.memory
      qsrc m B hLowD hQBefore j hj).trans (hQWords j hj)
  have hBD : B ≤ derivativeEnd N B:=by unfold derivativeEnd;omega
  obtain ⟨t1,a,heA,hhA,hpA,htA,hLeavesA,hFrontA,hOutA,hAB,hASpan,hAE,hAValues,hmA,hiA,hrA⟩:=
    NLAFFTClientMultipointAllocationResult.multipointProgram_allocated 32 N m psrc qsrc
      (derivativeEnd N B) (by decide) p queries hDegree
      (hPBefore.trans hBD) (hQBefore.trans hBD) {v with pc:=0} rfl
      hv0 hv1 hv15 hv16 hv17 hPWordsV hQWordsV
  have hDE : derivativeEnd N B ≤ firstEnd N m B:=by
    change _ ≤ NLAFFTClientMultipointAllocationResult.arenaEnd 32 N m (derivativeEnd N B)
    omega
  have hLowAD : ∀ x,x<derivativeEnd N B → a.memory x=d.memory x :=
    fun x hx=>(hmA x (Or.inl hx)).trans (congrFun hmV x)
  have cA : Cache N m psrc qsrc B a:=cv.transfer (fun i hi=>hiA i (by omega))
  let w:=run secondAssignments {a with pc:=0}
  obtain ⟨cw,hwValue,hwFront,hw0,hw1,hw15,hw16,hw17⟩:=
    second_values (s:={a with pc:=0}) (cA.transfer (fun _ _=>rfl)) hLeavesA hFrontA hOutA
  obtain ⟨heW,hhW,hpW⟩:=program_correct secondAssignments {a with pc:=0} rfl
  have hmW : w.memory=a.memory:=run_memory _ _
  have hDWordsW : ∀ i<N-1,readComplex w.memory B i=p.derivative.coeff i := by
    intro i hi
    rw [hmW]
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame d.memory a.memory
      B (N-1) (derivativeEnd N B) hLowAD le_rfl i hi).trans (hdWords i hi)
  have hQWordsW : ∀ j<m,readComplex w.memory qsrc j=queries j := by
    intro j hj
    rw [hmW]
    have hLow : ∀ x,x<B → a.memory x=initial.memory x :=
      fun x hx=>(hLowAD x (hx.trans_le hBD)).trans (hLowD x hx)
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame initial.memory a.memory
      qsrc m B hLow hQBefore j hj).trans (hQWords j hj)
  obtain ⟨t2,b,heB,hhB,hpB,htB,hLeavesB,hFrontB,hOutB,hBE,hBSpan,hBF,hBValues,hmB,hiB,hrB⟩:=
    NLAFFTClientMultipointAllocationResult.multipointProgram_allocated 32 (N-1) m B qsrc
      (firstEnd N m B) (by decide) p.derivative queries hdDegree hDE
      (hQBefore.trans (hBD.trans hDE)) {w with pc:=0} rfl
      hw0 hw1 hw15 hw16 hw17 hDWordsW hQWordsW
  have hEF : firstEnd N m B ≤ finalEnd N m B := by
    change _ ≤ NLAFFTClientMultipointAllocationResult.arenaEnd 32 (N-1) m (firstEnd N m B)
    omega
  have cB : Cache N m psrc qsrc B b:=cw.transfer (fun i hi=>hiB i (by omega))
  have hValueB : b.indices 99020=valueBase N m B:=
    (hiB 99020 (by decide)).trans hwValue
  let f:=run returnAssignments {b with pc:=0}
  obtain ⟨hf0,hf15,hf16,hf17⟩:=return_values (s:={b with pc:=0}) (cB.transfer (fun _ _=>rfl))
    hValueB hLeavesB hFrontB hOutB
  obtain ⟨heF,hhF,hpF⟩:=program_correct returnAssignments {b with pc:=0} rfl
  have hmF : f.memory=b.memory:=run_memory _ _
  let ticks:=13+1+(td+1+(5+1+(t1+1+(10+1+(t2+1+(9+1+0))))))
  have hTrace : ChainExecution sources initial ticks f :=
    ChainExecution.cons _ _ initial u f 13 _ heU hhU
      (ChainExecution.cons _ _ u d f td _ heD hhD
      (ChainExecution.cons _ _ d v f 5 _ heV hhV
      (ChainExecution.cons _ _ v a f t1 _ heA hhA
      (ChainExecution.cons _ _ a w f 10 _ heW hhW
      (ChainExecution.cons _ _ w b f t2 _ heB hhB
      (ChainExecution.cons _ [] b f f 9 0 heF hhF (ChainExecution.nil f)))))))
  let final:MachineState:={f with pc:=size}
  refine ⟨ticks,final,chain_executes initial f ticks hpc hTrace,program_halted final rfl,rfl,?_,?_⟩
  · dsimp [ticks,clock]
    omega
  · refine ⟨hf0,hf15,hf16,hf17,?_,?_,?_,?_,?_⟩
    · intro j hj
      change readComplex f.memory (valueBase N m B) j=p.eval (queries j)
      rw [hmF]
      have hLowBA : ∀ x,x<firstEnd N m B → b.memory x=a.memory x :=
        fun x hx=>(hmB x (Or.inl hx)).trans (congrFun hmW x)
      have hSpan : valueBase N m B+2*m ≤ firstEnd N m B:=hASpan.trans hAE
      exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame a.memory b.memory
        (valueBase N m B) m (firstEnd N m B) hLowBA hSpan j hj).trans
          (by simpa only [valueBase,hOutA] using hAValues j hj)
    · intro j hj
      change readComplex f.memory (derivativeBase N m B) j=p.derivative.eval (queries j)
      rw [hmF]
      simpa only [derivativeBase,hOutB] using hBValues j hj
    · intro x hx
      change f.memory x=initial.memory x
      rw [hmF]
      have hxB : x<firstEnd N m B ∨ finalEnd N m B ≤ x := by
        rcases hx with hx|hx
        · left;exact hx.trans_le (hBD.trans hDE)
        · exact Or.inr hx
      have hxA : x<derivativeEnd N B ∨ firstEnd N m B ≤ x := by
        rcases hx with hx|hx
        · left;exact hx.trans_le hBD
        · right;exact hEF.trans hx
      have hxD : x<B ∨ derivativeEnd N B ≤ x := by
        rcases hx with hx|hx
        · exact Or.inl hx
        · right;exact (hDE.trans hEF).trans hx
      exact (hmB x hxB).trans ((congrFun hmW x).trans
        ((hmA x hxA).trans ((congrFun hmV x).trans
        ((hmD x hxD).trans (congrFun hmU x)))))
    · intro i hi hout
      change f.indices i=initial.indices i
      exact (setup_index_frame _ _ (Or.inr (Or.inr (Or.inr rfl))) i hi hout).trans
        ((hiB i (by omega)).trans
        ((setup_index_frame _ _ (Or.inr (Or.inr (Or.inl rfl))) i hi hout).trans
        ((hiA i (by omega)).trans
        ((setup_index_frame _ _ (Or.inr (Or.inl rfl)) i hi hout).trans
        ((hiD i (by omega)).trans
        (setup_index_frame _ _ (Or.inl rfl) i hi hout))))))
    · intro i hi
      change f.registers i=initial.registers i
      exact (congrFun (run_reals returnAssignments _) i).trans ((hrB i hi).trans
        ((congrFun (run_reals secondAssignments _) i).trans ((hrA i hi).trans
        ((congrFun (run_reals firstAssignments _) i).trans ((hrD i (by omega)).trans
        (congrFun (run_reals cacheAssignments _) i))))))

end NLALocalIterationPolynomialJetExecution
end
