module

public import SpectralRegularisation.Implementation.PhaseTwinEvaluationCallsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseTwinEvaluationExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPhaseTwinEvaluationProgram
open NLAPhaseTwinEvaluationMetadata NLAPhaseTwinEvaluationCalls NLAMultipointAllocationResult

def finalEnd (k N Q m M B : ℕ) : ℕ := arenaEnd k Q m (arenaEnd k N m B)+4*m+(M+1)

theorem twinProgram_correct (k N Q m M ps qs nodes B : ℕ) (hk : 2 ≤ k)
    (p q : Polynomial ℂ) (points : ℕ → ℂ)
    (hpDegree : p.degree<(N:WithBot ℕ)) (hqDegree : q.degree<(Q:WithBot ℕ))
    (hPBefore : ps+2*N ≤ B) (hQBefore : qs+2*Q ≤ B) (hNodesBefore : nodes+2*m ≤ B)
    (D r : ℝ) (z : ℂ) (hD : 1 ≤ D) (hSpacing : 2*(M:ℝ) ≤ D) (hCount : m ≤ M)
    (s : MachineState) (hp : s.pc=0) (hI : Inputs N Q m ps qs nodes B M s)
    (hDWord : s.registers 44=D) (hzR : s.registers 41=z.re) (hzI : s.registers 42=z.im)
    (hr : s.registers 43=r)
    (hPWords : ∀ i<N,NLAPolynomialDegree.readComplex s.memory ps i=p.coeff i)
    (hQWords : ∀ i<Q,NLAPolynomialDegree.readComplex s.memory qs i=q.coeff i)
    (hWords : ∀ i<m,NLAPolynomialDegree.readComplex s.memory nodes i=points i) :
    ∃ ticks f j,execute (twinProgram k) ticks s=some f ∧ Halted (twinProgram k) f ∧
      f.pc=address k 6+169 ∧ ticks ≤ wholeClock k N Q m M ∧ f.indices 1=j ∧ j ≤ M ∧
      (⟨f.registers 4,f.registers 5⟩:ℂ)=NLAPhaseTrialResult.trialValue z D j ∧
      (∀ i<m,‖p.eval (points i)‖/(10*D) ≤
        ‖p.eval (points i)-((r:ℂ)*(⟨f.registers 4,f.registers 5⟩:ℂ))*q.eval (points i)‖) ∧
      (∀ x : ℕ,x<B ∨ finalEnd k N Q m M B ≤ x → f.memory x=s.memory x) ∧
      (∀ i : ℕ,40250 ≤ i → f.indices i=s.indices i) ∧
      (∀ v : ℕ,45 ≤ v → f.registers v=s.registers v) := by
  let u0:=prepared k 0 1 (pAssignments k) s
  have he0 : execute (twinProgram k) 10 s=some u0 :=
    assignments_execute k 0 1 (pAssignments k) (by decide) rfl s (by simpa [address,blockLengths] using hp)
  have hI0 : Inputs N Q m ps qs nodes B M u0 :=
    inputs_at_pc (inputs_run k N Q m ps qs nodes B M {s with pc:=0} (inputs_at_pc hI 0) (pAssignments k) (Or.inl rfl)) (address k 1)
  obtain ⟨hc0,hN0,hm0,hps0,hnodes0,hB0⟩:=p_ready k N Q m ps qs nodes B M {s with pc:=0} (inputs_at_pc hI 0)
  have hmem0 : u0.memory=s.memory := prepared_memory k 0 1 _ s
  obtain ⟨tp,u1,he1,hpc1,htp,hl1,hw1,ho1,hstart1,hspan1,hend1,hvals1,hmem1,hi1,hr1⟩:=
    multipoint_call k 1 2 N m ps nodes B hk (by decide) rfl p points hpDegree hPBefore hNodesBefore
      u0 rfl hN0 hm0 hps0 hnodes0 hB0 (by simpa only [hmem0] using hPWords) (by simpa only [hmem0] using hWords)
  have hB1 : B ≤ arenaEnd k N m B := by omega
  have hI1 : Inputs N Q m ps qs nodes B M u1 :=
    inputs_transfer N Q m ps qs nodes B M u0 u1 hI0 (by intro i hlo hhi;exact hi1 i (by omega))
  have hc1 : Constants k u1 := constants_transfer k u0 u1 (constants_at_pc hc0 (address k 1)) (by intro i hi;exact hi1 i (by omega))
  let u2:=prepared k 2 3 qAssignments u1
  have he2 : execute (twinProgram k) 11 u1=some u2 :=
    assignments_execute k 2 3 qAssignments (by decide) rfl u1 hpc1
  have hI2 : Inputs N Q m ps qs nodes B M u2 :=
    inputs_at_pc (inputs_run k N Q m ps qs nodes B M {u1 with pc:=0} (inputs_at_pc hI1 0) qAssignments (Or.inr (Or.inl rfl))) (address k 3)
  have hc2 : Constants k u2 := constants_at_pc (constants_run k {u1 with pc:=0} (constants_at_pc hc1 0) qAssignments (Or.inl rfl)) (address k 3)
  obtain ⟨hpOut2,hFront2,hN2,hm2,hqs2,hnodes2,hB2⟩:=
    q_ready k N Q m ps qs nodes B M {u1 with pc:=0} (inputs_at_pc hI1 0) (constants_at_pc hc1 0) ho1 hw1 hl1
  have hmem2 : u2.memory=u1.memory := prepared_memory k 2 3 _ u1
  have low1 : ∀ x : ℕ,x<B → u1.memory x=s.memory x := by
    intro x hx;exact (hmem1 x (Or.inl hx)).trans (congrFun hmem0 x)
  have hQ2 : ∀ i<Q,NLAPolynomialDegree.readComplex u2.memory qs i=q.coeff i := by
    intro i hi;rw [hmem2]
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory u1.memory qs Q B low1 hQBefore i hi).trans (hQWords i hi)
  have hNodes2 : ∀ i<m,NLAPolynomialDegree.readComplex u2.memory nodes i=points i := by
    intro i hi;rw [hmem2]
    exact (NLAPolynomialProductTreeLeafLoop.readComplex_low_frame s.memory u1.memory nodes m B low1 hNodesBefore i hi).trans (hWords i hi)
  obtain ⟨tq,u3,he3,hpc3,htq,hl3,hw3,ho3,hstart3,hspan3,hend3,hvals3,hmem3,hi3,hr3⟩:=
    multipoint_call k 3 4 Q m qs nodes (arenaEnd k N m B) hk (by decide) rfl q points hqDegree
      (hQBefore.trans hB1) (hNodesBefore.trans hB1) u2 rfl hN2 hm2 hqs2 hnodes2 hB2 hQ2 hNodes2
  have hB3 : arenaEnd k N m B ≤ arenaEnd k Q m (arenaEnd k N m B) := by omega
  have hI3 : Inputs N Q m ps qs nodes B M u3 :=
    inputs_transfer N Q m ps qs nodes B M u2 u3 hI2 (by intro i hlo hhi;exact hi3 i (by omega))
  have hc3 : Constants k u3 := constants_transfer k u2 u3 hc2 (by intro i hi;exact hi3 i (by omega))
  have hpOut3 : u3.indices 40210=outputBase k m B := (hi3 40210 (by decide)).trans hpOut2
  let u4:=prepared k 4 5 trialAssignments u3
  have he4 : execute (twinProgram k) 14 u3=some u4 :=
    assignments_execute k 4 5 trialAssignments (by decide) rfl u3 hpc3
  obtain ⟨hqOut4,hFront4,hFlags4,hm4,hM4,hp4,hq4,hb4,hout4⟩:=
    trial_ready k N Q m ps qs nodes B M (outputBase k m B) {u3 with pc:=0} (inputs_at_pc hI3 0) (constants_at_pc hc3 0) hpOut3 ho3 hw3 hl3
  have hmem4 : u4.memory=u3.memory := prepared_memory k 4 5 _ u3
  let u5:=phaseReady k u4
  have he5 : execute (twinProgram k) 1 u4=some u5 := denominator_execute k u4 rfl
  have hP5 : ∀ i<m,NLAOffsetPhaseRows.valueWord u5.memory (outputBase k m B) i=p.eval (points i) := by
    intro i hi
    change NLAPolynomialDegree.readComplex u4.memory (outputBase k m B) i=_
    rw [hmem4]
    have hLow : ∀ x : ℕ,x<arenaEnd k N m B → u3.memory x=u2.memory x := fun x hx=>hmem3 x (Or.inl hx)
    have hv:=NLAPolynomialProductTreeLeafLoop.readComplex_low_frame u2.memory u3.memory
      (outputBase k m B) m (arenaEnd k N m B) hLow (hspan1.trans hend1) i hi
    rw [hv,hmem2]
    exact hvals1 i hi
  have hQ5 : ∀ i<m,NLAOffsetPhaseRows.valueWord u5.memory (outputBase k m (arenaEnd k N m B)) i=q.eval (points i) := by
    intro i hi
    change NLAPolynomialDegree.readComplex u4.memory (outputBase k m (arenaEnd k N m B)) i=_
    rw [hmem4];exact hvals3 i hi
  have hD5 : u5.registers 31=D := by
    change u4.registers 44=D
    exact (congrFun (prepared_registers k 4 5 trialAssignments u3) 44).trans
      ((hr3 44 (by decide)).trans ((congrFun (prepared_registers k 2 3 qAssignments u1) 44).trans
        ((hr1 44 (by decide)).trans ((congrFun (prepared_registers k 0 1 (pAssignments k) s) 44).trans hDWord))))
  have hReal5 (v : ℕ) (hv : 32 ≤ v) (hne : v≠31) : u5.registers v=s.registers v := by
    simp only [u5,phaseReady,Function.update_of_ne hne]
    exact (congrFun (prepared_registers k 4 5 trialAssignments u3) v).trans
      ((hr3 v hv).trans ((congrFun (prepared_registers k 2 3 qAssignments u1) v).trans
        ((hr1 v hv).trans (congrFun (prepared_registers k 0 1 (pAssignments k) s) v))))
  obtain ⟨tf,f,j,heF,hhF,hpcF,htF,hj,hjM,hz,hpasses,hmF,hiF,hrF⟩:=
    NLAPhaseOffsetTrialExecution.evaluatedProgram_correct M m (outputBase k m B)
      (outputBase k m (arenaEnd k N m B)) (arenaEnd k Q m (arenaEnd k N m B))
      (arenaEnd k Q m (arenaEnd k N m B)+4*m) D r z hD hSpacing hCount
      ((hspan1.trans hend1).trans hB3) (hspan3.trans hend3) (by omega)
      {u5 with pc:=0} rfl hm4 hM4 hp4 hq4 hb4 hout4 hD5
      ((hReal5 41 (by decide) (by decide)).trans hzR)
      ((hReal5 42 (by decide) (by decide)).trans hzI)
      ((hReal5 43 (by decide) (by decide)).trans hr)
  have hstart : relocateState (beforeBlocks k 6).length {u5 with pc:=0}=u5 := by
    simp [u5,phaseReady,relocateState,beforeBlocks_length k 6 (by decide)]
  have he6:=embedProgram_execute (beforeBlocks k 6) NLAPhaseOffsetTrialProgram.evaluatedProgram [] .halt tf {u5 with pc:=0} f heF
  rw [hstart,←as_trial_embed] at he6
  have hh6:=embedProgram_halt_target (beforeBlocks k 6) NLAPhaseOffsetTrialProgram.evaluatedProgram [] .halt f hhF
  rw [←as_trial_embed] at hh6
  refine ⟨10+tp+11+tq+14+1+tf,relocateState (beforeBlocks k 6).length f,j,?_,hh6,?_,?_,hj,hjM,hz,?_,?_,?_,?_⟩
  · rw [execute_add,execute_add,execute_add,execute_add,execute_add,execute_add,
      he0,Option.bind_some,he1,Option.bind_some,he2,Option.bind_some,he3,Option.bind_some,
      he4,Option.bind_some,he5,Option.bind_some];exact he6
  · simp [relocateState,beforeBlocks_length k 6 (by decide),hpcF]
  · unfold wholeClock;omega
  · intro i hi;simpa only [relocateState,hP5 i hi,hQ5 i hi] using hpasses i hi
  · intro x hx
    have hpOut : x<B ∨ arenaEnd k N m B ≤ x := by rcases hx with h|h;exact Or.inl h;right;unfold finalEnd at h;omega
    have hqOut : x<arenaEnd k N m B ∨ arenaEnd k Q m (arenaEnd k N m B) ≤ x := by
      rcases hx with h|h;exact Or.inl (by omega);right;unfold finalEnd at h;omega
    have hrOut : x<arenaEnd k Q m (arenaEnd k N m B) ∨ arenaEnd k Q m (arenaEnd k N m B)+4*m ≤ x := by
      rcases hx with h|h;exact Or.inl (by omega);right;unfold finalEnd at h;omega
    have hfOut : x<arenaEnd k Q m (arenaEnd k N m B)+4*m ∨ finalEnd k N Q m M B ≤ x := by
      rcases hx with h|h;exact Or.inl (by omega);exact Or.inr h
    exact (hmF x hrOut hfOut).trans ((congrFun hmem4 x).trans
      ((hmem3 x hqOut).trans ((congrFun hmem2 x).trans ((hmem1 x hpOut).trans (congrFun hmem0 x)))))
  · intro i hi
    change f.indices i=s.indices i
    rw [hiF i (by omega)]
    exact (prepared_high k 4 5 i trialAssignments u3 hi (Or.inr (Or.inr rfl))).trans
      ((hi3 i (by omega)).trans ((prepared_high k 2 3 i qAssignments u1 hi (Or.inr (Or.inl rfl))).trans
        ((hi1 i (by omega)).trans (prepared_high k 0 1 i (pAssignments k) s hi (Or.inl rfl)))))
  · intro v hv
    exact (hrF v (by omega)).trans (hReal5 v (by omega) (by omega))

end NLAPhaseTwinEvaluationExecution
