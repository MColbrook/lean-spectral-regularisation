module


public import SpectralRegularisation.Implementation.RootAssemblyRetainedSortedWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixLayoutWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisWrite
open DeterministicSpectralRegularisation Matrix NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement
open NLARootAssemblyRetainedCollection NLARootAssemblyRetainedLabels NLARootSeedPhysicalGramVector

def collectArgs (src dest:ℕ):List Assignment:=[
  .literal 150019 0,.literal 150017 1,.literal 150018 2,
  .add 150010 150082 150019,.add 150011 src 150019,.add 150012 dest 150019,.add 150016 114011 150019,
  .literal 150014 0,.literal 150015 0]
def collectSetup (src dest:ℕ):=sequenceProgram (program (collectArgs src dest)) NLARootAssemblyRetainedCollection.square
def collectMatrix (src dest:ℕ):=sequenceProgram (collectSetup src dest) NLARootAssemblyRetainedScan.code

theorem collect_setup (src dest:ℕ) (s:MachineState) (pHi:150020≤src) (qHi:150020≤dest):
    let n:=s.indices 150082
    let x:=s.indices src
    let a:=s.indices dest
    let z:=s.indices 114011
    let cut:=(s.registers 114001)^2
    ∃ v,execute (collectSetup src dest) 11 {s with pc:=0}=some v ∧ Halted (collectSetup src dest) v ∧
      Accum n x a z 0 cut v {v with pc:=0} ∧ v.memory=s.memory ∧
      (∀ j,150020≤j → v.indices j=s.indices j) ∧ (∀ j,202≤j → v.registers j=s.registers j):=by
  intro n x a z cut
  let g:=run (collectArgs src dest) {s with pc:=0}
  have cfg:=program_correct (collectArgs src dest) {s with pc:=0} rfl
  have sq:execute NLARootAssemblyRetainedCollection.square 1 {g with pc:=0}=some (squared g) ∧ Halted NLARootAssemblyRetainedCollection.square (squared g):=by
    simp [execute,step,NLARootAssemblyRetainedCollection.square,squared,Halted]
  let v:=relocateState (program (collectArgs src dest)).length (squared g)
  have both:=execute_sequence _ _ {s with pc:=0} g _ _ _ cfg.1 cfg.2.1 sq.1
  have gd:g.indices 150010=n ∧ g.indices 150011=x ∧ g.indices 150012=a ∧ g.indices 150016=z ∧
      g.indices 150017=1 ∧ g.indices 150018=2 ∧ g.indices 150014=0 ∧ g.indices 150015=0:=by
    simp [g,n,x,a,z,collectArgs,run,applyAssignment,destination,value,Function.update_apply]
    split_ifs <;> omega
  obtain ⟨nn,xx,aa,zz,one,two,zero,count⟩:=gd
  have regs:g.registers=s.registers:=run_reals _ _
  have thr:v.registers 201=cut:=by simp [v,relocateState,squared,regs,cut,pow_two]
  have conf:Config n x a z cut v:=⟨nn,xx,aa,zz,one,two,thr⟩
  refine ⟨v,both,halted_sequence _ _ _ sq.2,empty_accum n x a z cut v conf zero count,run_memory _ _,?_,?_⟩
  · intro j hj;change g.indices j=s.indices j;apply run_index_outside;simp [collectArgs,destination];omega
  · intro j hj;have ne:j≠201:=by omega
    simpa [v,relocateState,squared,ne] using congrFun regs j

theorem collect_matrix (src dest:ℕ) (s:MachineState) (pHi:150020≤src) (qHi:150020≤dest)
    (room:s.indices src+2*s.indices 150082+2*(s.indices 150082*s.indices 150082)≤s.indices dest)
    (scoreRoom:s.indices 114011+2*s.indices 150082≤s.indices dest):
    let n:=s.indices 150082
    let x:=s.indices src
    let a:=s.indices dest
    let z:=s.indices 114011
    let cut:=(s.registers 114001)^2
    let L:=labels (values n z s) cut n
    ∃ t f,execute (collectMatrix src dest) t {s with pc:=0}=some f ∧ Halted (collectMatrix src dest) f ∧
      t≤n*(28*n+44)+13 ∧ f.indices 150015=L.length ∧
      (∀ j:Fin L.length,∀ row:Fin n,∀ h:j.val<n,readMatrix f.memory a n row ⟨j.val,h⟩=readMatrix s.memory x n row (L.get j)) ∧
      (∀ k,k<a ∨ a+2*(n*n)≤k → f.memory k=s.memory k) ∧
      (∀ j,150020≤j → f.indices j=s.indices j) ∧ (∀ j,202≤j → f.registers j=s.registers j):=by
  intro n x a z cut L
  obtain ⟨v,ev,hv,ready,vm,vi,vr⟩:=collect_setup src dest s pHi qHi
  obtain ⟨t,f,ef,hf,ct,done'⟩:=collect_from n x a z 0 cut v {v with pc:=0} ready room scoreRoom (Nat.zero_le _)
  have both:=execute_sequence _ _ {s with pc:=0} v f _ _ ev hv ef
  have vv:values n z v=values n z s:=by funext j;exact congrFun vm _
  have ls:labels (values n z v) cut n=L:=congrArg (fun u=>labels u cut n) vv
  refine ⟨_,_,both,halted_sequence _ _ _ hf,by simp at ct;omega,done'.count.trans (congrArg List.length ls),?_,
    fun i hi=>(done'.memory i hi).trans (congrFun vm i),fun j hj=>(done'.indices j hj).trans (vi j hj),fun j hj=>(done'.reals j (by omega)).trans (vr j hj)⟩
  intro j row h
  have col:=done'.columns j.val (by rw [ls];exact j.isLt) h
  have eq:=congrArg (fun u:EuclideanSpace ℂ (Fin n)=>u row) col
  change readMatrix f.memory a n row ⟨j.val,h⟩=_
  rw [NLARootSeedDualRowsMeaning.readMatrix_entry,NLARootSeedDualRowsMeaning.readMatrix_entry]
  change NLAPolynomialDegree.readComplex f.memory a (row.val*n+j.val)=NLAPolynomialDegree.readComplex v.memory x (row.val*n+((labels (values n z v) cut n)[j.val]'(by rw [ls];exact j.isLt)).val) at eq
  rw [List.get_eq_getElem]
  simpa only [vm,ls] using eq

end NLARootAssemblyBasisWrite
end
