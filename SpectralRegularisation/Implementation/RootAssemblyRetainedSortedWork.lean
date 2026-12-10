module


public import SpectralRegularisation.Implementation.RootAssemblyRetainedCollectionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace NLARootAssemblyRetainedCollection
open DeterministicSpectralRegularisation NLARootAssemblyRetainedLabels NLARootAssemblyRetainedGather
  NLARootAssemblyRetainedScan NLARootSeedPhysicalGramVector NLANaturalIndexCode NLABalancedRecoveryStageSequence

theorem collect_from (n x dest scores q : ℕ) (cut : ℝ) (original s : MachineState)
    (h : Accum n x dest scores q cut original s) (sep : x+2*n+2*(n*n)≤dest)
    (scoreEnd : scores+2*n≤dest) (qle : q≤n) :
    ∃ t o,execute code t s=some o ∧ Halted code o ∧ t≤(n-q)*(28*n+44)+1 ∧
      Accum n x dest scores n cut original {o with pc:=0} := by
  by_cases hq : q<n
  · obtain ⟨u,m,em,cu,step'⟩:=next n x dest scores q cut original s h sep scoreEnd hq
    obtain ⟨v,o,eo,hh,cv,result⟩:=collect_from n x dest scores (q+1) cut original m step' sep scoreEnd hq
    have clockStep : (n-q)*(28*n+44)=(n-(q+1))*(28*n+44)+(28*n+44) := by
      rw [show n-q=n-(q+1)+1 by omega,Nat.succ_mul]
    exact ⟨_,o,NLAScalarTrialSelector.execute_trans _ _ _ _ _ _ em eo,hh,by omega,result⟩
  · have full : q=n := by omega
    obtain ⟨ex,hh⟩:=exit_code s h.pc (by rw [h.cursor,h.nword,full])
    subst q
    refine ⟨_,_,ex,hh,by omega,?_⟩
    exact ⟨h.toConfig.transfer (fun _ _=>rfl) rfl,rfl,h.cursor,h.count,h.columns,h.memory,h.indices,h.reals⟩
termination_by n-q

def destBase (n x scores frontier : ℕ) := frontier+x+scores+2*(n*n)+4*n
def layout : List Assignment := [
  .literal 150019 0,.literal 150017 1,.literal 150018 2,
  .add 150010 0 150019,.add 150011 120002 150019,.add 150016 114011 150019,
  .literal 150014 0,.literal 150015 0,.mul 149919 150010 150010,.mul 149919 149919 150018,
  .add 150012 31 150011,.add 150012 150012 150016,.add 150012 150012 149919,
  .mul 149918 150010 150018,.add 150012 150012 149918,.add 150012 150012 149918,
  .add 150013 150012 149919]
def square : Program := [.mul 201 114001 114001 1,.halt]
def squared (s : MachineState) : MachineState :=
  {s with pc:=1,registers:=Function.update s.registers 201 (s.registers 114001*s.registers 114001)}
def header : Program := sequenceProgram (program layout) square
def collector : Program := sequenceProgram header NLARootAssemblyRetainedScan.code

theorem empty_accum (n x dest scores : ℕ) (cut : ℝ) (m : MachineState)
    (cfg : Config n x dest scores cut m) (zero : m.indices 150014=0) (count : m.indices 150015=0) :
    Accum n x dest scores 0 cut m {m with pc:=0} := by
  refine ⟨cfg.transfer (fun _ _=>rfl) rfl,rfl,zero,?_,?_,fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl⟩
  · exact count
  · intro i hi;change i<0 at hi;omega

theorem header_run (s : MachineState) (pc : s.pc=0) :
    let n:=s.indices 0
    let x:=s.indices 120002
    let scores:=s.indices 114011
    let dest:=destBase n x scores (s.indices 31)
    let cut:=(s.registers 114001)^2
    ∃ m,execute header 19 s=some m ∧ Halted header m ∧ m.memory=s.memory ∧
      m.indices 150013=dest+2*(n*n) ∧
      Accum n x dest scores 0 cut m {m with pc:=0} := by
  intro n x scores dest cut
  let l:=run layout s
  have el:=program_correct layout s pc
  have sq : execute square 1 {l with pc:=0}=some (squared l) ∧ Halted square (squared l) := by
    simp [execute,DeterministicSpectralRegularisation.step,square,squared,Halted]
  have ex:=execute_sequence (program layout) square s l (squared l) _ 1 el.1 el.2.1 sq.1
  let m:=relocateState (program layout).length (squared l)
  have natArgs : m.indices 150010=n ∧ m.indices 150011=x ∧ m.indices 150012=dest ∧ m.indices 150016=scores ∧
      m.indices 150017=1 ∧ m.indices 150018=2 ∧ m.indices 150014=0 ∧ m.indices 150015=0 ∧ m.indices 150013=dest+2*(n*n) := by
    simp [m,squared,relocateState,l,layout,run,applyAssignment,destination,value,dest,destBase,n,x,scores]
    constructor <;> ring
  obtain ⟨nn,xx,dd,ss,one,two,zero,count,end'⟩:=natArgs
  have hr : m.registers 201=cut := by
    change (Function.update l.registers 201 (l.registers 114001*l.registers 114001)) 201=_
    simp only [Function.update_self,show l.registers=s.registers from run_reals layout s]
    exact (pow_two _).symm
  have cfg : Config n x dest scores cut m := ⟨nn,xx,dd,ss,one,two,hr⟩
  have ready := empty_accum n x dest scores cut m cfg zero count
  have mem : m.memory=s.memory := run_memory layout s
  have eh : Halted header m := halted_sequence _ _ _ sq.2
  have er : execute header 19 s=some m := ex
  exact ⟨m,er,eh,mem,end',ready⟩

structure Outcome (n x dest scores : ℕ) (cut : ℝ) (s o : MachineState) : Prop where
  nword : o.indices 150010=n
  destword : o.indices 150012=dest
  outputWord : o.indices 150013=dest+2*(n*n)
  count : o.indices 150015=(labels (values n scores s) cut n).length
  columns : ∀ i : ℕ, ∀ hi : i<(labels (values n scores s) cut n).length, ∀ hn : i<n,
    matrixColumn n dest o.memory ⟨i,hn⟩=matrixColumn n x s.memory (labels (values n scores s) cut n)[i]
  memory : ∀ a,a<dest ∨ dest+2*(n*n)≤a → o.memory a=s.memory a

theorem gather (s : MachineState) (pc : s.pc=0) :
    let n:=s.indices 0
    let x:=s.indices 120002
    let scores:=s.indices 114011
    let dest:=destBase n x scores (s.indices 31)
    let cut:=(s.registers 114001)^2
    ∃ t o,execute collector t s=some o ∧ Halted collector o ∧ t≤100*(n+1)^2 ∧
      Outcome n x dest scores cut s o := by
  intro n x scores dest cut
  obtain ⟨m,em,hm,mm,end',start⟩:=header_run s pc
  have sep : x+2*n+2*(n*n)≤dest := by dsimp [dest,destBase];omega
  have scoreEnd : scores+2*n≤dest := by dsimp [dest,destBase];omega
  obtain ⟨u,o,eo,hh,cu,done'⟩:=collect_from n x dest scores 0 cut m {m with pc:=0} start sep scoreEnd (Nat.zero_le _)
  have ex:=execute_sequence header NLARootAssemblyRetainedScan.code s m o 19 u em hm eo
  have ev : values n scores m=values n scores s := by funext i;exact congrFun mm _
  refine ⟨_,_,ex,halted_sequence _ _ _ hh,?_,done'.nword,done'.destword,?_,?_,?_,?_⟩
  · simp only [Nat.sub_zero] at cu;nlinarith only [cu,Nat.zero_le (n^2),Nat.zero_le n]
  · have savedIdx : o.indices 150013=m.indices 150013 := by
      exact execute_keeps_index NLARootAssemblyRetainedScan.code 150013 u {m with pc:=0} o (by unfold programKeepsIndex;decide) eo
    exact savedIdx.trans end'
  · change o.indices 150015=(labels (values n scores s) cut n).length
    simpa only [ev] using done'.count
  · intro i hi hn
    have result:=done'.columns i (by simpa only [ev] using hi) hn
    change matrixColumn n dest o.memory ⟨i,hn⟩=matrixColumn n x s.memory (labels (values n scores s) cut n)[i]
    simpa only [ev,mm] using result
  · exact fun a ha=>(done'.memory a ha).trans (congrFun mm a)

end NLARootAssemblyRetainedCollection
end
