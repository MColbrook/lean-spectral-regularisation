module

public import SpectralRegularisation.Implementation.RootBatchScoreNormalizationSetupWork
public import SpectralRegularisation.Implementation.RootBatchScoreNormalizationLoopWork
public import SpectralRegularisation.Implementation.RootBatchDispatchWork

@[expose] public section

/-! Complete executable normalization and publication at the public
all-point selector ports. Every quotient is produced by charged real
arithmetic, and earlier data remain readable after the scan. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Normalize
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def normalizeProgram : Program := sequenceProgram (program setup) (sequenceProgram loop finishCode)

structure Ready (a b : MachineState) : Prop where
  dim : b.indices 0=a.indices 0
  query : b.indices 114001=a.indices 113707
  alphaTable : b.indices 114002=a.indices 31
  betaTable : b.indices 114003=a.indices 16
  frontier : b.indices 31=a.indices 31+2*a.indices 0
  threshold : b.registers 114001=4194304*(a.indices 0:ℝ)/a.registers 106180
  values : ∀ j,j<a.indices 0→b.memory (a.indices 31+2*j)=quotient a j
  memory : ∀ x,x<a.indices 31 ∨ a.indices 31+2*a.indices 0≤x→b.memory x=a.memory x
  indices : ∀ i,i≠31→(i<114001 ∨ 114004 ≤ i)→(i<130708 ∨ 130731 ≤ i)→b.indices i=a.indices i
  reals : ∀ i,9 ≤ i→i≠114001→b.registers i=a.registers i

theorem normalize_correct (a : MachineState) (pc : a.pc=0) (rad : a.registers 106180≠0)
    (xs : a.indices 15+2*a.indices 0≤a.indices 31) (ps : a.indices 17+2*a.indices 0≤a.indices 31)
    (nz : ∀ j,j<a.indices 0→inputDen a j≠0) :
    ∃ t b,execute normalizeProgram t a=some b ∧ Halted normalizeProgram b ∧
      t≤15*a.indices 0+17 ∧ Ready a b := by
  obtain ⟨ei,hi,si⟩:=setup_correct a pc
  let u:={init a with pc:=0}
  have iu (i : ℕ) (h1 : i<114001 ∨ 114004 ≤ i) (h2 : i<130708 ∨ 130731 ≤ i) :
      u.indices i=a.indices i:=si.indices i h1 h2
  have eq0 : u.indices 0=a.indices 0:=iu 0 (by decide) (by decide)
  have eqF : u.indices 31=a.indices 31:=iu 31 (by decide) (by decide)
  have exa : u.indices 15=a.indices 15:=iu 15 (by decide) (by decide)
  have expa : u.indices 17=a.indices 17:=iu 17 (by decide) (by decide)
  have eqmem : u.memory=a.memory:=si.memory
  have eqreal : u.registers=a.registers:=si.reals
  have d (j : ℕ) : inputDen u j=inputDen a j:=by unfold inputDen;rw [expa,eqmem]
  have qt (j : ℕ) : quotient u j=quotient a j:=by unfold quotient;rw [d,eqmem,exa]
  obtain ⟨t,v,ev,hv,sw,time⟩:=loop_correct u rfl si.counter si.one si.two
    (by rwa [exa,eq0,eqF]) (by rwa [expa,eq0,eqF]) (by intro j hj;rw [d];exact nz _ (eq0 ▸ hj))
  have vi (i : ℕ) (hw : kept i) : v.indices i=u.indices i:=sw.indices _ hw
  have vr (i : ℕ) (hw : 7 ≤ i) : v.registers i=a.registers i:=(sw.reals _ hw).trans (congrFun eqreal _)
  have radius : v.registers 106180≠0:=by rw [vr 106180 (by decide)];exact rad
  obtain ⟨ef,hf⟩:=finish_correct {v with pc:=0} rfl radius
  let stop:=finishState {v with pc:=0}
  have e2:=execute_sequence loop finishCode u v stop t 5 ev hv ef
  have h2:=halted_sequence loop finishCode stop hf
  have e3:=execute_sequence (program setup) (sequenceProgram loop finishCode) a (init a) (relocateState loop.length stop)
    9 (t+1+5) ei hi e2
  let f:=relocateState (program setup).length (relocateState loop.length stop)
  have nV : v.indices 0=a.indices 0:=(vi 0 (Or.inl (by decide))).trans eq0
  have zero : v.indices 130708=0:=(vi 130708 (Or.inl (by decide))).trans si.zero
  have ending : v.indices 130730=a.indices 31+2*a.indices 0:=(vi 130730 (Or.inr (Or.inl (by decide)))).trans si.finish
  refine ⟨9+1+(t+1+5),f,e3,halted_sequence _ _ _ h2,?_,?_⟩
  · rw [eq0] at time;omega
  · constructor
    · simpa [f,stop,relocateState,finishState] using nV
    · simpa [f,stop,relocateState,finishState] using (vi 114001 (Or.inl (by decide))).trans si.query
    · simpa [f,stop,relocateState,finishState] using (vi 114002 (Or.inl (by decide))).trans si.alphaTable
    · simpa [f,stop,relocateState,finishState] using (vi 114003 (Or.inl (by decide))).trans si.betaTable
    · simp [f,stop,relocateState,finishState,zero,ending]
    · simp [f,stop,relocateState,finishState,vr _ (by decide : 7≤106180),nV]
    · intro j hj
      have w:=sw.values j (eq0.symm ▸ hj)
      rw [eqF,qt] at w
      exact w
    · intro x hx
      exact (sw.memory x (by rwa [eqF,eq0])).trans (congrFun eqmem x)
    · intro i he h1 h2
      change Function.update v.indices 31 _ i=a.indices i
      rw [Function.update_of_ne he,vi i (by unfold kept;omega),iu i h1 h2]
    · intro i h9 ne
      have u7 : i≠7:=by omega
      have u8 : i≠8:=by omega
      simp [f,stop,relocateState,finishState,u7,u8,ne,vr _ (by omega : 7 ≤ i)]

end NLARootBatch.Normalize
end
