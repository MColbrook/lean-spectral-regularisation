module

public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryConfigWork
public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryInputsWork
public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryGeneratorsWork

@[expose] public section

/-! A configured table operation pays for twelve setup instructions and
one transfer. It preserves the caller's address book and all words outside
the table's explicitly allocated interval. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralAuxiliaryLayout
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
  NLARootGeneralAuxiliaryInputs NLARootGeneralAuxiliaryProduct NLAFFTClientCauchyDenseCanonicalData
  NLAFFTClientResolventStoredSourceData NLAStructuredCorrection NLAAuxiliaryCauchyNodes

def tableProgram (k a b : ℕ) (v : ℚ) (kernel : Program) : Program :=
  sequenceProgram (configProgram k a b v) kernel

structure TableRun (p : Program) (bound lo hi : ℕ) (s f : MachineState) (ticks : ℕ) : Prop where
  execution : execute p ticks s=some f
  halted : Halted p f
  clock : ticks ≤ bound
  memory : ∀ x, x < lo ∨ hi ≤ x → f.memory x=s.memory x
  indices : ∀ i, 128000 ≤ i → f.indices i=s.indices i
  reals : ∀ i, 32 ≤ i → f.registers i=s.registers i

theorem finish_table {k a b u cost lo hi : ℕ} {v : ℚ} (kernel : Program)
    {s c f : MachineState} (ec : execute (configProgram k a b v) 12 s=some c)
    (hc : Halted (configProgram k a b v) c) (config : Configured k a b v s c)
    (ef : execute kernel u {c with pc:=0}=some f) (hf : Halted kernel f) (hu : u ≤ cost)
    (mem : ∀ x, x < lo ∨ hi ≤ x → f.memory x=c.memory x)
    (idx : ∀ i, 128000 ≤ i → f.indices i=c.indices i)
    (regs : ∀ i, 32 ≤ i → f.registers i=c.registers i) :
    TableRun (tableProgram k a b v kernel) (13+cost) lo hi s
      (relocateState (configProgram k a b v).length f) (13+u) := by
  refine ⟨execute_sequence _ _ s c f 12 u ec hc ef,halted_sequence _ _ _ hf,by omega,?_,?_,?_⟩
  · intro x hx
    exact (mem x hx).trans (congrFun config.memory x)
  · intro i hi
    exact (idx i hi).trans (config.indices i (by omega))
  · intro i hi
    exact (regs i hi).trans (config.reals i (by omega))

theorem table_nodes {g : Layout} (s : MachineState) (pc : s.pc=0) (h : Book g s)
    (port : ℕ) (v : ℚ) :
    ∃ ticks f,TableRun (tableProgram 0 0 port v NLASourceAuxiliaryNodeProgram.nodeProgram)
      (13+(9*g.n+5)) (bank s port) (bank s port+2*g.n) s f ticks ∧
      vectorWords g.n f.memory (bank s port)=shiftedNodes (v:ℝ) := by
  obtain ⟨c,ec,hc,cfg⟩:=configure 0 0 port v s pc
  obtain ⟨t,f,ex,hh,ht,words,mem,idx,regs⟩:=node_stage g.n (bank s port) (v:ℝ)
    {c with pc:=0} rfl (cfg.count_eq.trans h.order) cfg.real_part cfg.dest_eq
  exact ⟨_,_,finish_table _ ec hc cfg ex hh ht mem
    (fun i hi=>idx i (by omega)) (fun i hi=>regs i (by omega)),funext words⟩

theorem table_ones {g : Layout} (s : MachineState) (pc : s.pc=0) (h : Book g s) :
    ∃ ticks f,TableRun (tableProgram 0 0 14 1 NLAComplexConstantFill.fillProgram)
      (13+(6*g.n+4)) g.ones (g.ones+2*g.n) s f ticks ∧
      rawMatrix f.memory g.ones g.n 1=onesColumn g.n ∧ rawMatrix f.memory g.ones 1 g.n=onesRow g.n := by
  obtain ⟨c,ec,hc,cfg⟩:=configure 0 0 14 1 s pc
  have one : (⟨c.registers 8,c.registers 9⟩:ℂ)=1 := by
    apply Complex.ext <;> simp [cfg.real_part,cfg.imag_part]
  obtain ⟨f,ex,hh,wc,wr,mem,idx,regs⟩:=ones_stage g.n g.ones {c with pc:=0} rfl
    (cfg.count_eq.trans h.order) (cfg.fill_eq.trans h.ones) one
  exact ⟨_,_,finish_table _ ec hc cfg ex hh le_rfl mem
    (fun i hi=>idx i (by omega)) (fun i _=>congrFun regs i),wc,wr⟩

theorem table_negative {g : Layout} (s : MachineState) (pc : s.pc=0) (h : Book g s) (live : Live g) :
    ∃ ticks f,TableRun (tableProgram 10 4 15 0 NLASourceWordNegation.negateProgram)
      (13+(7*(2*(g.n*g.r))+7)) g.negative (g.negative+2*(g.n*g.r)) s f ticks ∧
      rawMatrix f.memory g.negative g.n g.r= -rawMatrix s.memory g.qptr g.n g.r := by
  obtain ⟨c,ec,hc,cfg⟩:=configure 10 4 15 0 s pc
  have bound : g.qptr+2*(g.n*g.r) ≤ g.negative := by
    have hq:=live.qptr
    simp only [Layout.negative,Layout.ones,Layout.right]
    simpa only [←Nat.mul_assoc] using (show g.qptr+2*g.n*g.r ≤ g.front+2*g.n+2*g.n+2*g.n by omega)
  obtain ⟨u,f,ex,hh,ht,wm,mem,idx,regs⟩:=negative_stage g.n g.r g.qptr g.negative {c with pc:=0} rfl
    (by simpa only [Nat.mul_assoc] using cfg.count_eq.trans h.rectangle)
    (cfg.src_eq.trans h.qptr) (cfg.dest_eq.trans h.negative) bound
  refine ⟨_,_,finish_table _ ec hc cfg ex hh ht mem (fun i hi=>idx i (by omega))
    (fun i hi=>regs i (by omega)),?_⟩
  change rawMatrix f.memory g.negative g.n g.r=_
  change rawMatrix f.memory g.negative g.n g.r= -rawMatrix c.memory g.qptr g.n g.r at wm
  rwa [cfg.memory] at wm

theorem table_identity {g : Layout} (s : MachineState) (pc : s.pc=0) (h : Book g s) :
    ∃ ticks f,TableRun (tableProgram 0 0 16 0 NLAIdentityPaddingProgram.paddingProgram)
      (13+100*(g.n*g.n+1)) g.identity (g.identity+4*g.n*g.n) s f ticks ∧
      rawMatrix f.memory g.identity g.n g.n=1 := by
  obtain ⟨c,ec,hc,cfg⟩:=configure 0 0 16 0 s pc
  obtain ⟨u,f,ex,hh,ht,w,mem,idx,regs⟩:=identity_stage g.n g.identity {c with pc:=0} rfl cfg.pad_zero
    (cfg.pad_order.trans h.order) (cfg.pad_src.trans h.identity) (cfg.pad_dest.trans h.identity)
  refine ⟨_,_,finish_table _ ec hc cfg ex hh ht mem (fun i hi=>idx i (by omega))
    (fun i hi=>regs i (by omega)),?_⟩
  exact (NLARootInitialCandidateFrames.raw_square _ _ _).trans w

end NLARootGeneralAuxiliaryLayout
end
