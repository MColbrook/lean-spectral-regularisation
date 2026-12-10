module

public import SpectralRegularisation.Implementation.RootGeneralGeneratorLeftWork
public import SpectralRegularisation.Implementation.OrdinaryRectangularTransposeExecutionWork

@[expose] public section

/-! Configure and run the ordinary rectangular transpose on whatever
dimensions and pointers its caller has computed in the high register bank. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLARootGeneralAuxiliaryLayout
  NLARootGeneralAuxiliaryProduct NLAFFTClientCauchyDenseCanonicalData NLABalancedRecoveryStageSequence
  NLAOrdinaryRectangularTransposeData NLAOrdinaryRectangularTransposeProgram

def transposeArgs (rows cols src dst : ℕ) : List Assignment :=
  [.literal 30 0,.add 3200 (128000+rows) 30,.add 3201 (128000+cols) 30,
   .add 3202 (128000+src) 30,.add 3203 (128000+dst) 30]

theorem transpose_frame (rows cols src dst : ℕ) (s : MachineState) (i : ℕ) (hi : 3204 ≤ i) :
    (run (transposeArgs rows cols src dst) s).indices i=s.indices i := by
  apply run_index_outside
  intro e he
  simp only [transposeArgs,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega

theorem transpose_args (rows cols src dst : ℕ) (s : MachineState) :
    Inputs (bank s rows) (bank s cols) (bank s src) (bank s dst)
      (run (transposeArgs rows cols src dst) s) := by
  let code:=transposeArgs rows cols src dst
  let t:=run code s
  have safe : NLANaturalIndexSSA.Safe code := by
    simp [code,transposeArgs,NLANaturalIndexSSA.Safe,NLANaturalIndexSSA.sources,destination] <;> omega
  have eqs:=NLANaturalIndexSSA.run_equations code safe s
  have zero : t.indices 30=0:=eqs (.literal 30 0) (by simp [code,transposeArgs])
  have cp (d k : ℕ) (hm : Assignment.add d (128000+k) 30 ∈ code) : t.indices d=bank s k := by
    have e:=eqs _ hm
    change t.indices d=t.indices (128000+k)+t.indices 30 at e
    rw [zero,Nat.add_zero] at e
    exact e.trans (transpose_frame _ _ _ _ s _ (by omega))
  exact ⟨cp 3200 rows (by simp [code,transposeArgs]),cp 3201 cols (by simp [code,transposeArgs]),
    cp 3202 src (by simp [code,transposeArgs]),cp 3203 dst (by simp [code,transposeArgs])⟩

def trProgram (row col src dst : ℕ) : Program :=
  sequenceProgram (NLANaturalIndexCode.program (transposeArgs row col src dst)) transposeProgram

theorem transpose_call {r c source output : ℕ} (row col src dst : ℕ) (s : MachineState) (pc : s.pc=0)
    (args : Inputs r c source output (run (transposeArgs row col src dst) s))
    (hs : Separated r c source output) :
    ∃ ticks f, Step (trProgram row col src dst) (6+transposeClock r c) output s f ticks ∧
      rawMatrix f.memory output c r=(rawMatrix s.memory source r c).transpose := by
  let ready:=run (transposeArgs row col src dst) s
  let input:={ready with pc:=0}
  have inp : Inputs r c source output input:=⟨args.rowCount,args.columnCount,args.sourceBase,args.outputBase⟩
  have eqm : input.memory=s.memory:=run_memory _ _
  obtain ⟨ee,he,_⟩:=NLANaturalIndexCode.program_correct (transposeArgs row col src dst) s pc
  obtain ⟨u,f,ex,hh,_,clock,_,_,_,_,w,mem,idx,reg⟩:=
    NLAOrdinaryRectangularTransposeExecution.transposeProgram_correct r c source output hs input rfl inp
  have sx:=execute_sequence _ _ s ready f 5 u ee he ex
  refine ⟨_,_,⟨sx,halted_sequence _ _ _ hh,by omega,?_,?_,?_⟩,?_⟩
  · intro x hx
    exact (mem x (Or.inl hx)).trans (congrFun eqm x)
  · intro i hi
    exact (idx i (by omega)).trans (transpose_frame row col src dst s i (by omega))
  · intro i hi
    exact (reg i (by omega)).trans (congrFun (run_reals (transposeArgs row col src dst) s) i)
  · apply Matrix.ext
    intro j i
    change NLAPolynomialDegree.readComplex f.memory output (j.val*r+i.val)=
      NLAPolynomialDegree.readComplex s.memory source (i.val*c+j.val)
    simpa only [NLAToomStridedGather.complexWord,NLAPolynomialDegree.readComplex,eqm,Nat.mul_comm] using
      w j.val j.isLt i.val i.isLt

end NLARootGeneralGenerator
end
