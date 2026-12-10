module

public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryProductArgsWork
public import SpectralRegularisation.Implementation.SkinnyDenseRootWork

@[expose] public section

/-! The dense matrix U and the product YU are already stored. Their
left multiplication by the thin G and by a row of ones uses the ordinary
checked skinny-by-dense program, including its transposes. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralAuxiliaryRight
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootGeneralAuxiliaryProduct NLAFFTClientCauchyDenseCanonicalData

def args (width dense thin output : ℕ) : List Assignment :=
  [.literal 30 0,.add 1700 128000 30,.add 1701 (128000+width) 30,.add 1702 (128000+dense) 30,
    .add 1703 (128000+thin) 30,.add 1704 (128000+output) 30]

theorem arg_frame (w a b o : ℕ) (s : MachineState) (i : ℕ) (hi : 1705 ≤ i) :
    (run (args w a b o) s).indices i=s.indices i := by
  apply run_index_outside
  intro e he
  simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega

theorem arg_values (w a b o : ℕ) (s : MachineState) :
    NLASkinnyDenseProgram.Inputs (bank s 0) (bank s w) (bank s a) (bank s b) (bank s o)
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
  exact ⟨cp 1700 0 (by simp [code,args]),cp 1701 w (by simp [code,args]),
    cp 1702 a (by simp [code,args]),cp 1703 b (by simp [code,args]),cp 1704 o (by simp [code,args])⟩

def program {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (w a b o : ℕ) : Program :=
  sequenceProgram (NLANaturalIndexCode.program (args w a b o)) (NLASkinnyDenseProgram.skinnyDenseProgram scheme)

theorem multiply {q R n width dense thin output : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (hq : 2 ≤ q) (w a b o : ℕ) (s : MachineState) (pc : s.pc=0)
    (ports : NLASkinnyDenseProgram.Inputs n width dense thin output (run (args w a b o) s)) :
    ∃ ticks f,execute (program scheme w a b o) ticks s=some f ∧ Halted (program scheme w a b o) f ∧
      ticks ≤ 7+NLASkinnyDenseProgram.rootClock q R n width ∧
      rawMatrix f.memory output width n=rawMatrix s.memory thin width n*rawMatrix s.memory dense n n ∧
      (∀ x, x < output → f.memory x=s.memory x) ∧ (∀ i, 1730 ≤ i → f.indices i=s.indices i) ∧
      (∀ i, 9 ≤ i → f.registers i=s.registers i) := by
  let ready:=run (args w a b o) s
  let input:={ready with pc:=0}
  have inputs : NLASkinnyDenseProgram.Inputs n width dense thin output input :=
    ⟨ports.n_eq,ports.w_eq,ports.left_eq,ports.right_eq,ports.output_eq⟩
  obtain ⟨hs,hh,_⟩:=NLANaturalIndexCode.program_correct (args w a b o) s pc
  obtain ⟨u,f,ex,halt,_,ct,prod,_,mem,ix,reg⟩:=
    NLASkinnyDenseRoot.skinnyDenseProgram_correct scheme hq n width dense thin output input rfl inputs
  have eqm : input.memory=s.memory := run_memory _ _
  have run:=execute_sequence _ _ s ready f 6 u hs hh ex
  refine ⟨_,_,run,halted_sequence _ _ _ halt,by omega,?_,?_,?_,?_⟩
  · change rawMatrix f.memory output width n=_
    simp only [NLARootInitialCandidateFrames.raw_readRect]
    rw [prod,eqm]
  · intro x hx
    exact (mem x (Or.inl hx) (Or.inl (by dsimp [NLASkinnyDenseProgram.freshBase];omega))).trans (congrFun eqm x)
  · intro i hi
    exact (ix i hi).trans (arg_frame w a b o s i (by omega))
  · intro i hi
    exact (reg i hi).trans (congrFun (run_reals (args w a b o) s) i)

end NLARootGeneralAuxiliaryRight
end
