module

public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryLayoutWork

@[expose] public section

/-! Configure the real constants and address inputs of each auxiliary table
kernel using ordinary instructions. The three port numbers and the rational
constant are static program parameters. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralAuxiliaryLayout
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootGeneralAuxiliaryProduct
  NLABalancedRecoveryStageSequence

def literals (v : ℚ) : Program := [.literal 8 v 1,.literal 9 0 2,.halt]
def withLiterals (v : ℚ) (s : MachineState) : MachineState :=
  {s with pc:=2,registers:=Function.update (Function.update s.registers 8 (v:ℝ)) 9 0}

theorem literals_exec (v : ℚ) (s : MachineState) (hp : s.pc=0) :
    execute (literals v) 2 s=some (withLiterals v s) ∧ Halted (literals v) (withLiterals v s) := by
  simp [execute,step,literals,withLiterals,hp,Halted]

def tableArgs (count src dst : ℕ) : List Assignment :=
  [.literal 30 0,.add 0 (128000+count) 30,.add 15 (128000+src) 30,
    .add 16 (128000+dst) 30,.add 17 (128000+dst) 30,.literal 1100 0,
    .add 1101 128000 30,.add 1102 (128000+dst) 30,.add 1103 (128000+dst) 30]

def configProgram (count src dst : ℕ) (v : ℚ) : Program :=
  sequenceProgram (literals v) (NLANaturalIndexCode.program (tableArgs count src dst))

structure Configured (count src dst : ℕ) (v : ℚ) (s f : MachineState) : Prop where
  count_eq : f.indices 0=bank s count
  src_eq : f.indices 15=bank s src
  fill_eq : f.indices 16=bank s dst
  dest_eq : f.indices 17=bank s dst
  real_part : f.registers 8=(v:ℝ)
  imag_part : f.registers 9=0
  pad_zero : f.indices 1100=0
  pad_order : f.indices 1101=bank s 0
  pad_src : f.indices 1102=bank s dst
  pad_dest : f.indices 1103=bank s dst
  memory : f.memory=s.memory
  indices : ∀ i, 1104 ≤ i → f.indices i=s.indices i
  reals : ∀ i, 10 ≤ i → f.registers i=s.registers i

theorem table_frame (k a b : ℕ) (s : MachineState) (i : ℕ) (hi : 1104 ≤ i) :
    (run (tableArgs k a b) s).indices i=s.indices i := by
  apply run_index_outside
  intro e he
  simp only [tableArgs,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega

theorem configure (k a b : ℕ) (v : ℚ) (s : MachineState) (hp : s.pc=0) :
    ∃ f,execute (configProgram k a b v) 12 s=some f ∧ Halted (configProgram k a b v) f ∧
      Configured k a b v s f := by
  let x:=withLiterals v s
  let x0:={x with pc:=0}
  let code:=tableArgs k a b
  let t:=run code x0
  let f:=relocateState (literals v).length t
  have ix (i : ℕ) (hi : 1104 ≤ i) : t.indices i=s.indices i := table_frame k a b x0 i hi
  have safe : NLANaturalIndexSSA.Safe code := by
    simp [code,tableArgs,NLANaturalIndexSSA.Safe,NLANaturalIndexSSA.sources,destination] <;> omega
  have eqs:=NLANaturalIndexSSA.run_equations code safe x0
  have zero : t.indices 30=0 := eqs (.literal 30 0) (by simp [code,tableArgs])
  have cp (d slot : ℕ) (hm : Assignment.add d (128000+slot) 30 ∈ code) :
      t.indices d=bank s slot := by
    have he:=eqs _ hm
    change t.indices d=t.indices (128000+slot)+t.indices 30 at he
    rw [zero,Nat.add_zero] at he
    exact he.trans (ix _ (by omega))
  obtain ⟨el,hl⟩:=literals_exec v s hp
  obtain ⟨ei,hi,_⟩:=NLANaturalIndexCode.program_correct code x0 rfl
  have all:=execute_sequence (literals v) (NLANaturalIndexCode.program code) s x t 2 code.length el hl ei
  have reg : t.registers=x0.registers := run_reals _ _
  refine ⟨f,all,halted_sequence _ _ _ hi,cp 0 k (by simp [code,tableArgs]),
    cp 15 a (by simp [code,tableArgs]),cp 16 b (by simp [code,tableArgs]),cp 17 b (by simp [code,tableArgs]),
    ?_,?_,eqs (.literal 1100 0) (by simp [code,tableArgs]),cp 1101 0 (by simp [code,tableArgs]),
    cp 1102 b (by simp [code,tableArgs]),cp 1103 b (by simp [code,tableArgs]),run_memory _ _,ix,?_⟩
  · change t.registers 8=_
    rw [reg];simp [x0,x,withLiterals]
  · change t.registers 9=_
    rw [reg];simp [x0,x,withLiterals]
  · intro i hi
    change t.registers i=_
    rw [reg]
    simp [x0,x,withLiterals,Function.update_of_ne (by omega : i≠9),Function.update_of_ne (by omega : i≠8)]

end NLARootGeneralAuxiliaryLayout
end
