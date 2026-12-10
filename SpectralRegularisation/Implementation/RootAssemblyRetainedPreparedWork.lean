module


public import SpectralRegularisation.Implementation.RootAssemblyRetainedGramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyRetainedGram
open DeterministicSpectralRegularisation NLARootSeedPhysicalGramParameters NLARootSeedPhysicalGramVector
  NLARootSeedPhysicalGramMath NLARootSeedGramSchmidt NLARootSeedPhysicalGramProgram
  NLARootAssemblyCoordinateInvariant NLARootAssemblyCoordinateDriver NLARootAssemblyCoordinateOuter
  NLABalancedRecoveryStageSequence

theorem prefix_from (n source output reference residual frontier p b : ℕ)
    (f : Fin n → E n) (c : Fin n → ℂ) (s : MachineState) (hp : p≤n)
    (ind : LinearIndepOn ℂ f (ids n p)) (h : Prefix n source output reference residual frontier p b f c s) :
    ∃ t o d,execute prefixProgram t s=some o ∧ Halted prefixProgram o ∧ t≤(p-b)*charge n+2 ∧
      Current n source output reference residual frontier p p 0 f f d {o with pc:=0} ∧ Frame source frontier s o := by
  by_cases hb : b<p
  · obtain ⟨u,m,d,em,cu,nxt,fm⟩:=one n source output reference residual frontier p b f c s hp hb ind h
    obtain ⟨v,o,e,eo,hh,cv,done',fo⟩:=prefix_from n source output reference residual frontier p (b+1) f d m hp ind nxt
    have clockStep : (p-b)*charge n=(p-(b+1))*charge n+charge n := by
      rw [show p-b=p-(b+1)+1 by omega,Nat.succ_mul]
    have ex:=NLAScalarTrialSelector.execute_trans prefixProgram u v s m o em eo
    refine ⟨_,_,e,ex,hh,by omega,done',?_⟩
    exact ⟨fun a ha=>(fo.memory a ha).trans (fm.memory a ha),
      fun i hi=>(fo.indices i hi).trans (fm.indices i hi),fun i hi=>(fo.reals i hi).trans (fm.reals i hi)⟩
  · have bEq : b=p := by have := h.before;omega
    obtain ⟨ex,hh⟩:=exit_run s h.pc (by rw [h.target,h.counter,bEq])
    have pm : Parameters n source output reference residual frontier (finish s) := by
      apply h.toParameters.transfer
      intro i hi
      simp [fixedIndices] at hi
      rcases hi with v|v|v|v|v|v|v|v|v|v <;> subst i <;> simp [finish]
    refine ⟨_,_,c,ex,hh,by omega,?_,?_⟩
    · exact ⟨pm.pc_transfer _,rfl,by simpa [finish] using h.counter.trans bEq,
        by simp [finish],h.scalars,h.source_columns,fun i hi=>h.previous i (bEq ▸ hi),good_start f hp ind⟩
    · refine ⟨fun _ _=>rfl,?_,fun _ _=>rfl⟩
      intro i hi
      have e : i≠150000 := by omega
      simp [finish,e]
termination_by p-b

def preparedProgram : Program := sequenceProgram prefixProgram loop

theorem prepared (n source output reference residual frontier p : ℕ)
    (f : Fin n → E n) (s : MachineState) (hp : p≤n)
    (ind : LinearIndepOn ℂ f (ids n p)) (params : Parameters n source output reference residual frontier s)
    (pc : s.pc=0) (co : s.indices 92010=0) (target : s.indices 150002=p)
    (src : ∀ i : Fin n,matrixColumn n source s.memory i=f i) :
    ∃ t o g d,execute preparedProgram t s=some o ∧ Halted preparedProgram o ∧ t≤950*(n+1)^3 ∧
      Done n source output reference residual frontier p f g d o ∧ Frame source frontier s o := by
  let c : Fin n → ℂ := fun _=>1
  obtain ⟨u,m,d,em,hm,cu,cur,fm⟩:=prefix_from n source output reference residual frontier p 0 f c s hp ind
    ⟨params,pc,co,target,Nat.zero_le _,fun i=>one_ne_zero,src,fun _ hi=>False.elim (by omega)⟩
  obtain ⟨v,o,g,e,eo,hh,cv,done',fo⟩:=run_from n source output reference residual frontier p p 0 f f d {m with pc:=0} cur
  have ex:=execute_sequence prefixProgram loop s m o u v em hm eo
  refine ⟨_,_,g,e,ex,halted_sequence _ _ _ hh,?_,?_,?_⟩
  · simp only [Nat.sub_zero] at cu cv
    have mult:=Nat.mul_le_mul_right (charge n) hp
    have hu : u≤n*charge n+2 := by omega
    unfold charge at hu cv
    nlinarith only [hu,cv,Nat.zero_le (n^3),Nat.zero_le (n^2),Nat.zero_le n]
  · exact ⟨done'.toParameters.pc_transfer _,done'.counter,done'.independent,done'.scalars,done'.source_columns,
      done'.output_columns,done'.original,done'.standard⟩
  · exact ⟨fun a ha=>(fo.memory a ha).trans (fm.memory a ha),
      fun i hi=>(fo.indices i hi).trans (fm.indices i hi),fun i hi=>(fo.reals i hi).trans (fm.reals i hi)⟩

def fromSourceProgram : Program := sequenceProgram (NLANaturalIndexCode.program saveAssignments) preparedProgram

/-- Starting with matrix words and an independent retained prefix, the fixed program computes
all prefix residuals and then fills the complement. There is no precomputed Gram input. -/
theorem from_source (n source output p : ℕ) (s : MachineState) (hp : p≤n)
    (ind : LinearIndepOn ℂ (matrixColumn n source s.memory) (ids n p)) (pc : s.pc=0)
    (hn : s.indices 0=n) (hs : s.indices 91060=source) (ho : s.indices 91070=output)
    (target : s.indices 150002=p) (span' : source+2*(n*n)≤output) :
    ∃ t o g d,execute fromSourceProgram t s=some o ∧ Halted fromSourceProgram o ∧ t≤984*(n+1)^3 ∧
      Done n source output (output+2*(n*n)) (output+2*(n*n)+2*n) (output+2*(n*n)+2*n+2*n) p
        (matrixColumn n source s.memory) g d o ∧ Frame source (output+2*(n*n)+2*n+2*n) s o := by
  let m:=NLANaturalIndexCode.run saveAssignments s
  have start:=NLANaturalIndexCode.program_correct saveAssignments s pc
  have params:=save_parameters n source output s hn hs ho span'
  have co : m.indices 92010=0 := (NLARootSeedPhysicalGramState.save_values s).2.2.2.2.2.2.2.1
  have static (i : ℕ) (hi : 150001 ≤ i) := execute_keeps_index (NLANaturalIndexCode.program saveAssignments) i _ _ _
    (programIndexWritesBelow_keeps _ 150001 i (by unfold programIndexWritesBelow;decide) hi) start.1
  have realHigh (i : ℕ) (hi : 200 ≤ i) := NLARealRegisterFrames.execute_keeps_large_reals (NLANaturalIndexCode.program saveAssignments) 200 _ _ _
    (by unfold NLARealRegisterFrames.programRealWritesBelow;decide) start.1 i hi
  have mem : m.memory=s.memory := NLANaturalIndexCode.run_memory saveAssignments s
  obtain ⟨u,o,g,d,eo,hh,cu,done',frame⟩:=prepared _ _ _ _ _ _ p (matrixColumn n source s.memory)
    {m with pc:=0} hp ind (params.pc_transfer _) rfl co
    ((static 150002 (by decide)).trans target) (fun i=>congrArg (fun a=>matrixColumn n source a i) mem)
  have ex:=execute_sequence (NLANaturalIndexCode.program saveAssignments) preparedProgram s m o _ u start.1 start.2.1 eo
  refine ⟨_,_,g,d,ex,halted_sequence _ _ _ hh,?_,?_,?_⟩
  · change 32+1+u≤984*(n+1)^3
    nlinarith only [cu,Nat.zero_le (n^3),Nat.zero_le (n^2),Nat.zero_le n]
  · exact ⟨done'.toParameters.pc_transfer _,done'.counter,done'.independent,done'.scalars,done'.source_columns,
      done'.output_columns,done'.original,done'.standard⟩
  · exact ⟨fun a ha=>(frame.memory a ha).trans (congrFun mem a),
      fun i hi=>(frame.indices i hi).trans (static i hi),fun i hi=>(frame.reals i hi).trans (realHigh i hi)⟩

end NLARootAssemblyRetainedGram
end
