module

public import SpectralRegularisation.Implementation.RootBatchReferenceInversePrefixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.GroupDriver NLANaturalIndexCode
def zeroInverseCounter:Program:=[.literal 191001 0 1,.halt]
def reserveInverseRows:List Assignment:=[.literal 191004 0,.add 191000 31 191004,.add 31 31 190490,.add 180012 190481 191004]
def prepareInverseRows:=sequenceProgram (program reserveInverseRows) zeroInverseCounter
def buildInverseRows:=sequenceProgram prepareInverseRows (countedGroups scatterInverseSlot)

theorem prepare_inverse_rows (a:MachineState) (pc:a.pc=0):
    ∃ f,execute prepareInverseRows 6 a=some f ∧ Halted prepareInverseRows f ∧
      f.indices 191000=a.indices 31 ∧ f.indices 31=a.indices 31+a.indices 190490 ∧
      f.indices 180012=a.indices 190481 ∧ f.registers 191001=0 ∧ f.memory=a.memory ∧
      (∀ k,k∉[191004,191000,31,180012] → f.indices k=a.indices k) ∧ ∀ k,k≠191001 → f.registers k=a.registers k:=by
  obtain ⟨prep,hp,_⟩:=program_correct reserveInverseRows a pc
  let b:={run reserveInverseRows a with pc:=0}
  let f:={b with pc:=1,registers:=Function.update b.registers 191001 0}
  have go:execute zeroInverseCounter 1 b=some f:=by simp [zeroInverseCounter,b,f,execute,step]
  have hf:Halted zeroInverseCounter f:=rfl
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ prep hp go,halted_sequence _ _ _ hf,?_,?_,?_,?_,rfl,?_,?_⟩
  all_goals first | (intro k good;simp at good;simp [f,b,relocateState,reserveInverseRows,run,applyAssignment,destination,value,Function.update_apply,good]) |
    simp [f,b,relocateState,reserveInverseRows,run,applyAssignment,destination,value]

theorem build_inverse_rows {n:ℕ} (xs:List (Fin n)) (a:MachineState) (pc:a.pc=0)
    (dim:a.indices 190490=n) (count:a.indices 190481=xs.length) (nd:xs.Nodup)
    (words:StoredOrdinals xs (a.indices 190480) a.memory) (room:a.indices 190480+xs.length≤a.indices 31):
    ∃ t f,execute buildInverseRows t a=some f ∧ Halted buildInverseRows f ∧
      t≤xs.length*(23+11*Nat.clog 2 (n+1))+11 ∧ f.indices 191000=a.indices 31 ∧
      f.indices 31=a.indices 31+n ∧ StoredInverse xs (a.indices 31) f.memory ∧
      (∀ y,y<a.indices 31 ∨ a.indices 31+n≤y → f.memory y=a.memory y) ∧
      (∀ k,inverseIndexKept k → k∉[191004,191000,31,180012,181220,183048] → f.indices k=a.indices k) ∧
      ∀ k,inverseRealKept k → f.registers k=a.registers k:=by
  obtain ⟨b,prep,hp,base,top,amt,zero,bm,bi,br⟩:=prepare_inverse_rows a pc
  let c:={b with pc:=0}
  let B:=a.indices 31
  let P:=a.indices 190480
  have p0:c.indices 190480=P:=bi 190480 (by decide)
  have cnt:c.indices 180012=xs.length:=amt.trans count
  have ew:StoredOrdinals xs P c.memory:=by change StoredOrdinals xs P b.memory;rw [bm];exact words
  have step:=scatter_inverse_step xs B P c nd ew room base p0
  have ix(k:ℕ)(u:k≠181220)(v:k≠183048):(groupStart c).indices k=c.indices k:=by
    simp [groupStart,groupSetup,run,applyAssignment,destination,value,Function.update_apply,u,v]
  have init:InversePrefix xs B P c 0 (groupStart c):=by
    refine ⟨?_,?_,?_,fun k _ u v=>ix k u v,?_⟩
    · exact (congrFun (run_reals groupSetup c) 191001).trans (by simpa only [Nat.cast_zero] using zero)
    · intro i hi _;omega
    · intros;rfl
    · intros;rfl
  obtain ⟨times,g,_,_,_,fin,ex,hg,clock⟩:=execute_counted_groups _ _ _ _ step c rfl cnt init
  have up:times.sum≤xs.length*(21+11*Nat.clog 2 (n+1)):=by simpa using clock
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ prep hp ex,halted_sequence _ _ _ hg,?_,
    (fin.indices 191000 (by decide) (by decide) (by decide)).trans base,?_,?_,?_,?_,?_⟩
  · change 6+1+(times.sum+2*xs.length+4)≤_;nlinarith
  · change g.indices 31=_;rw [fin.indices 31 (by decide) (by decide) (by decide)];change b.indices 31=_;rw [top,dim]
  · exact fun j hj=>fin.active j hj hj
  · intro y out;exact (fin.outside y out).trans (congrFun bm _)
  · intro k ok safe;simp at safe
    exact (fin.indices k ok (by tauto) (by tauto)).trans (bi k (by simp;tauto))
  · intro k ok;exact (fin.reals k ok).trans (br k ok.2.1)
end NLARootBatch.MomentGeometry
end
