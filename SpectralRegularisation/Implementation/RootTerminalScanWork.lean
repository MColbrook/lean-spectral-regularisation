module

public import SpectralRegularisation.Implementation.RootTerminalMarkedWork
public import SpectralRegularisation.Implementation.RootFirstIndividualUpdatePairWork

@[expose] public section

/-! A fixed RAM scan finds the first maximum among all physical
score words. At flag three it returns an actual violating label. Reuses
the stored-complex argmax kernel NLAComplexArgmax.argmax_correct. -/
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalDirection
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator BigOperators

def prepareScan : Program := [.indexLiteral 6 0 1,.indexAdd 5 114011 6 2,.halt]

def scanProgram : Program := sequenceProgram prepareScan NLAComplexArgmax.argmaxProgram

theorem scan_chosen {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program}
    {p : Parameters} {s : MachineState} (h : Result n A δ seed p s)
    (flag : s.indices 120190=3) :
    ∃ (ticks : ℕ) (f : MachineState) (i : Fin n),
      execute scanProgram ticks {s with pc:=0}=some f ∧ Halted scanProgram f ∧
      ticks≤12*n+10 ∧ f.indices 4=i.val ∧ f.indices 0=n ∧ f.memory=s.memory ∧
      (∀ k,7≤k → f.indices k=s.indices k) ∧ (∀ r,5≤r → f.registers r=s.registers r) ∧
      (∀ k : Fin n, NLARootFirstIndividualGain.scoreWord s k≤NLARootFirstIndividualGain.scoreWord s i) ∧
      (Qterm p)^2<NLARootFirstIndividualGain.scoreWord s i ∧
      Qterm p<‖basisProjector (matrix n s 120002) (matrix n s 120003) i‖ /
        NLASpectralBounds.nearestGap (nodes n s) i := by
  classical
  let prep : MachineState:={s with pc:=2,indices:=Function.update (Function.update s.indices 6 0) 5 (s.indices 114011)}
  have er : execute prepareScan 2 {s with pc:=0}=some prep := by simp [execute,step,prepareScan,prep]
  have hr : Halted prepareScan prep:=rfl
  let v : ℕ→ℂ:=fun j=>NLAPolynomialDegree.readComplex s.memory (s.indices 114011) j
  have realWord (j : Fin n) : v j=(NLARootFirstIndividualGain.scoreWord s j:ℂ) := by
    change NLAPolynomialDegree.readComplex _ _ _=_
    unfold NLARootFirstIndividualGain.scoreWord
    rw [(h.selector_words j).2.1]
    simp
  have hn : 2≤n:=h.parameter_n ▸ p.order
  have nonneg (j : Fin n) : 0≤NLARootFirstIndividualGain.scoreWord s j := by
    rw [(NLARootFirstIndividualGain.stored_score_identity h hn j).2.1];positivity
  have nv (j : Fin n) : ‖v j‖=NLARootFirstIndividualGain.scoreWord s j := by
    rw [realWord,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nonneg j)]
  obtain ⟨t,u,j,run,halt,cost,jn,jout,_,maximal,_,memory,dim,_,indices,regs⟩:=
    NLAComplexArgmax.argmax_correct n (s.indices 114011) (by omega) v {prep with pc:=0} rfl
      (by simpa [prep] using h.reference.dimension) (by simp [prep]) (by intro k hk;exact ⟨rfl,rfl⟩)
  let i : Fin n:=⟨j,jn⟩
  have hi (k : Fin n) : NLARootFirstIndividualGain.scoreWord s k≤NLARootFirstIndividualGain.scoreWord s i := by
    rw [←nv k,←nv i];exact maximal k k.isLt
  obtain ⟨_,k,violet,_⟩:=flag_three h flag
  have si := violet.trans_le (hi k)
  have sq := si
  rw [(NLARootFirstIndividualGain.stored_score_identity h hn i).2.1] at sq
  have gp:=(NLASpectralBounds.nearestGap_positive_attained_minimum _ h.reference.injective i
    (NLASpectralBounds.fin_has_other_index hn i)).1
  refine ⟨2+1+t,relocateState prepareScan.length u,i,execute_sequence _ _ _ _ _ _ _ er hr run,
    halted_sequence _ _ _ halt,by omega,jout,dim,memory,?_,regs,hi,si,?_⟩
  · intro k hk
    exact (indices k hk).trans (by simp [prep,Function.update_of_ne (by omega : k≠5),Function.update_of_ne (by omega : k≠6)])
  · exact (sq_lt_sq₀ (div_nonneg (by norm_num) p.radius_positive.le) (div_nonneg (norm_nonneg _) gp.le)).mp sq

end NLARootTerminalDirection
end
