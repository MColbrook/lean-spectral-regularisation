module

public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryProductArgsWork
public import SpectralRegularisation.Implementation.DenseSkinnyRootWork
public import SpectralRegularisation.Implementation.SkinnyDenseSetupWork

@[expose] public section

/-! The square-by-thin kernel reads two original arrays and materializes
their product above all live cells. The six setup words and one transfer
are included in the clock. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralSquareThin
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootGeneralAuxiliaryProduct NLAFFTClientCauchyDenseCanonicalData

def args (width dense thin output : ℕ) : List Assignment :=
  [.literal 30 0,.add 1600 128000 30,.add 1601 (128000+width) 30,.add 1602 (128000+dense) 30,
    .add 1603 (128000+thin) 30,.add 1604 (128000+output) 30]

theorem arg_frame (w a b o : ℕ) (s : MachineState) (i : ℕ) (hi : 1605 ≤ i) :
    (run (args w a b o) s).indices i=s.indices i := by
  apply run_index_outside
  intro e he
  simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega

theorem arg_values (w a b o : ℕ) (s : MachineState) :
    NLADenseSkinnySetup.RawInputs (bank s 0) (bank s w) (bank s a) (bank s b) (bank s o)
      (run (args w a b o) s) := by
  let code:=args w a b o
  let t:=run code s
  have safe : NLANaturalIndexSSA.Safe code := by
    simp [code,args,NLANaturalIndexSSA.Safe,NLANaturalIndexSSA.sources,destination] <;> omega
  have eqs:=NLANaturalIndexSSA.run_equations code safe s
  have zero : t.indices 30=0:=eqs (.literal 30 0) (by simp [code,args])
  have cp (d k : ℕ) (hm : Assignment.add d (128000+k) 30 ∈ code) : t.indices d=bank s k := by
    have he:=eqs _ hm
    change t.indices d=t.indices (128000+k)+t.indices 30 at he
    rw [zero,Nat.add_zero] at he
    exact he.trans (arg_frame _ _ _ _ s _ (by omega))
  exact ⟨cp 1600 0 (by simp [code,args]),cp 1601 w (by simp [code,args]),
    cp 1602 a (by simp [code,args]),cp 1603 b (by simp [code,args]),cp 1604 o (by simp [code,args])⟩

def program {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (w a b o : ℕ) : Program :=
  sequenceProgram (NLANaturalIndexCode.program (args w a b o)) (NLADenseSkinnyProgram.denseSkinnyProgram scheme)

theorem multiply {q R n width dense thin output : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (hq : 2 ≤ q) (w a b o : ℕ) (s : MachineState) (pc : s.pc=0)
    (ports : NLADenseSkinnySetup.RawInputs n width dense thin output (run (args w a b o) s)) :
    ∃ ticks f,execute (program scheme w a b o) ticks s=some f ∧ Halted (program scheme w a b o) f ∧
      ticks ≤ 7+NLADenseSkinnyRoot.rootClock q R n width ∧
      rawMatrix f.memory output n width=rawMatrix s.memory dense n n*rawMatrix s.memory thin n width ∧
      (∀ x, x < output → f.memory x=s.memory x) ∧ (∀ i, 1630 ≤ i → f.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → f.registers i=s.registers i) := by
  let ready:=run (args w a b o) s
  let input:={ready with pc:=0}
  have inputs : NLADenseSkinnySetup.RawInputs n width dense thin output input :=
    ⟨ports.n_eq,ports.w_eq,ports.left_eq,ports.right_eq,ports.output_eq⟩
  obtain ⟨hs,hh,_⟩:=NLANaturalIndexCode.program_correct (args w a b o) s pc
  obtain ⟨u,f,ex,halt,_,ct,prod,_,mem,ix,reg⟩:=
    NLADenseSkinnyRoot.denseSkinnyProgram_correct scheme hq n width dense thin output input rfl inputs
  have eqm : input.memory=s.memory := run_memory _ _
  have run:=execute_sequence _ _ s ready f 6 u hs hh ex
  refine ⟨_,_,run,halted_sequence _ _ _ halt,by omega,?_,?_,?_,?_⟩
  · change rawMatrix f.memory output n width=_
    rw [eqm] at prod
    simpa only [NLARootInitialCandidateFrames.raw_readRect,NLASkinnyDenseSetup.readDense_eq_readRect,
      NLASkinnyDenseSetup.readSkinny_eq_readRect] using prod
  · intro x hx
    exact (mem x (Or.inl hx) (Or.inl (by dsimp [NLADenseSkinnySetup.freshBase];omega))).trans (congrFun eqm x)
  · intro i hi
    exact (ix i hi).trans (arg_frame w a b o s i (by omega))
  · intro i hi
    exact (reg i hi).trans (congrFun (run_reals (args w a b o) s) i)

end NLARootGeneralSquareThin
end
