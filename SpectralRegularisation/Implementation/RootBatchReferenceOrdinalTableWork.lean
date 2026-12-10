module

public import SpectralRegularisation.Implementation.RootBatchReferenceOrdinalStepWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.GroupDriver NLABalancedRecoveryStageSequence NLANaturalIndexCode
def ordinalReservations:List Assignment:=[.literal 190547 0,.literal 190548 1,.add 190544 31 190547,.add 180012 190490 190548,.add 31 31 180012]
def ordinalZero:Program:=[.literal 190545 0 1,.halt]
def beginOrdinals:=sequenceProgram (program ordinalReservations) ordinalZero
def makeOrdinals:=sequenceProgram beginOrdinals (countedGroups writeOrdinal)
theorem begin_ordinals (a:MachineState) (pc:a.pc=0):
    ∃ f,execute beginOrdinals 7 a=some f ∧ Halted beginOrdinals f ∧ f.indices 190544=a.indices 31 ∧
      f.indices 180012=a.indices 190490+1 ∧ f.indices 31=a.indices 31+(a.indices 190490+1) ∧
      f.registers 190545=0 ∧ f.memory=a.memory ∧
      (∀ k,k∉[31,180012,190544,190547,190548] → f.indices k=a.indices k) ∧
      ∀ k,k≠190545 → f.registers k=a.registers k:=by
  obtain ⟨p,h,_⟩:=program_correct ordinalReservations a pc
  let b:={run ordinalReservations a with pc:=0}
  let f:={b with pc:=1,registers:=Function.update b.registers 190545 0}
  have ex:execute ordinalZero 1 b=some f:=by simp [ordinalZero,execute,step,show b.pc=0 from rfl,f]
  have hf:Halted ordinalZero f:=rfl
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ p h ex,halted_sequence _ _ _ hf,?_,?_,?_,?_,rfl,?_,?_⟩
  all_goals first | (intro k no;simp at no;simp [b,f,ordinalReservations,run,applyAssignment,destination,value,relocateState,Function.update_apply,no]) |
    simp [b,f,ordinalReservations,run,applyAssignment,destination,value,relocateState]
theorem make_ordinals (n:ℕ) (a:MachineState) (pc:a.pc=0) (dim:a.indices 190490=n):
    ∃ t f,execute makeOrdinals t a=some f ∧ Halted makeOrdinals f ∧ t≤6*(n+1)+12 ∧
      f.indices 190544=a.indices 31 ∧ f.indices 31=a.indices 31+(n+1) ∧
      (∀ i,i≤n → f.memory (f.indices 190544+i)=(i:ℝ)) ∧ (∀ z,z<a.indices 31 → f.memory z=a.memory z) ∧
      (∀ k,k∉[31,180012,181220,183048,190544,190545,190547,190548] → f.indices k=a.indices k) ∧
      ∀ k,k≠190545 → k≠190546 → f.registers k=a.registers k:=by
  obtain ⟨b,prep,hb,ptr,m,top,zero,bm,bi,br⟩:=begin_ordinals a pc
  let e:={b with pc:=0}
  let B:=a.indices 31
  have cnt:e.indices 180012=n+1:=m.trans (by rw [dim])
  have step:=ordinal_step (n+1) B e ptr
  have init:OrdinalPrefix (n+1) B e 0 (groupStart e):=by
    refine ⟨(congrFun (run_reals groupSetup e) 190545).trans (by simpa only [Nat.cast_zero] using zero),?_,?_,?_,?_⟩
    · intro i impossible;omega
    · intros;rfl
    · intro k ok;simp at ok;simp [groupStart,groupSetup,run,applyAssignment,destination,value,Function.update_apply,ok]
    · intros;rfl
  obtain ⟨ts,g,_,_,_,fin,ex,hg,cost⟩:=execute_counted_groups writeOrdinal (n+1) _ _ step e rfl cnt init
  have sum:ts.sum≤(n+1)*4:=by simpa using cost
  have base:g.indices 190544=B:=(fin.ix 190544 (by decide)).trans ptr
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ prep hb ex,halted_sequence _ _ _ hg,?_,base,?_,?_,?_,?_,?_⟩
  · change 7+1+(ts.sum+2*(n+1)+4)≤_;omega
  · change g.indices 31=_;rw [fin.ix 31 (by decide)];change b.indices 31=_;rw [top,dim]
  · intro i le;change g.memory (g.indices 190544+i)=_;rw [base];exact fin.words i (by omega)
  · intro k below;exact (fin.outside k (Or.inl below)).trans (congrFun bm k)
  · intro k ok;simp at ok
    exact (fin.ix k (by simp;tauto)).trans (bi k (by simp;tauto))
  · intro k q r;exact (fin.rx k q r).trans (br k q)
end NLARootBatch.MomentGeometry
end
