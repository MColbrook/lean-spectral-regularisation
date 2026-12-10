module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetTestOrdinalWork
public import SpectralRegularisation.Implementation.RootBatchReferenceMaskedAtlasEntryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 17000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLANaturalIndexCode NLABalancedRecoveryStageSequence
def routeFirstOrdinal:List Assignment:=[.literal 193221 0,.add 185240 193220 193221]
def clearNear:List Assignment:=[.literal 190565 0,.literal 190566 0]
def listedNonempty:=sequenceProgram (program routeFirstOrdinal) testLowOrdinal
def selectListedNear:=IndexTest.code 193220 31 listedNonempty (program clearNear)
def NearChoice {k:ℕ}(x:Fin k→ℂ)(z:ℂ)(T:ℕ)(s:MachineState):Prop:=
    (s.indices 190565=0 ∨ s.indices 190565=1) ∧
      (∀ i,firstFar z (x i) T=none ↔ s.indices 190565=1 ∧ s.indices 190566=i.val) ∧
      (s.indices 190565=1 → ∃ i:Fin k,s.indices 190566=i.val)
theorem choose_listed_near {k T:ℕ}(x:Fin k→ℂ)(z:ℂ)(xs:List (Fin k))(a:MachineState)(pc:a.pc=0)
    (size:xs.length≤1)(covers:∀ i,firstFar z (x i) T=none → i∈xs)
    (top:a.indices 31=a.indices 193220+xs.length)(words:StoredOrdinals xs (a.indices 193220) a.memory)
    (level:a.indices 190345=T)(depth:a.indices 190302=T)(paths:∀ i,PathWords x T (a.indices 190340) a.memory i)
    (radius:a.registers 190368=(2:ℝ)^T)(point:pointAt a=z):
    ∃ t f,execute selectListedNear t a=some f ∧ Halted selectListedNear f ∧ t≤65+11*Nat.clog 2 (k+1) ∧
      NearChoice x z T f ∧ f.memory=a.memory ∧
      (∀ j,ordinalIKept j → j≠185240 → j≠193221 → f.indices j=a.indices j) ∧
      ∀ j,ordinalRKept j → f.registers j=a.registers j:=by
  let c:MachineState:={a with pc:=0}
  cases xs with
  | nil=>
    have zero:=program_correct clearNear c rfl
    let g:=run clearNear c
    have flag:g.indices 190565=0:=by simp [g,clearNear,run,applyAssignment,destination,value]
    have none:¬a.indices 193220<a.indices 31:=by simp at top;omega
    obtain ⟨go,hf⟩:=IndexTest.take_false 193220 31 listedNonempty (program clearNear) a g 2 pc (by omega) zero.1 zero.2.1
    refine ⟨_,_,go,hf,by omega,⟨Or.inl flag,?_,fun on=>False.elim (by change g.indices 190565=1 at on;omega)⟩,run_memory _ _,?_,fun j _=>congrFun (run_reals clearNear c) j⟩
    · intro i;constructor
      · intro h;exact False.elim (List.not_mem_nil (covers i h))
      · intro h; exact False.elim (by have one:g.indices 190565=1:=h.1;omega)
    · intro j safe _ _
      apply run_index_outside clearNear c j;intro op hit eq
      have no:=safe.2
      have skip:j∉clearNear.map destination:=by simp [clearNear,destination];simp at no;tauto
      exact skip (List.mem_map.mpr ⟨op,hit,eq.symm⟩)
  | cons i rest=>
    have rest0:rest=[]:=by apply List.length_eq_zero_iff.mp;simp only [List.length_cons] at size;omega
    subst rest
    have nonempty:a.indices 193220<a.indices 31:=by simp at top;omega
    have init:=program_correct routeFirstOrdinal c rfl
    let d:MachineState:={run routeFirstOrdinal c with pc:=0}
    have ptr:d.indices 185240=a.indices 193220:=by simp [d,c,routeFirstOrdinal,run,applyAssignment,destination,value]
    have dm:d.memory=a.memory:=run_memory _ _
    have dr:d.registers=a.registers:=run_reals _ _
    have di(j:ℕ)(neq:j≠185240)(ne:j≠193221):d.indices j=a.indices j:=by
      simp [d,c,routeFirstOrdinal,run,applyAssignment,destination,value,Function.update_apply,neq,ne]
    have pp:PathWords x T (d.indices 190340) d.memory i:=by rw [di _ (by decide) (by decide),dm];exact paths i
    have point':pointAt d=z:=by rw [←point];exact Complex.ext (congrFun dr _) (congrFun dr _)
    have first:d.memory (d.indices 185240)=(i.val:ℝ):=by rw [ptr,dm];simpa using words 0 (by simp)
    obtain ⟨u,f,run,hf,price,flag,binary,ord,mem,idx,reg⟩:=test_low_ordinal x z i d rfl first
      ((di _ (by decide) (by decide)).trans level) ((di _ (by decide) (by decide)).trans depth) pp ((congrFun dr _).trans radius) point'
    have combine:=execute_sequence _ _ _ _ _ _ _ init.1 init.2.1 run
    obtain ⟨go,halt⟩:=IndexTest.take_true 193220 31 listedNonempty (program clearNear) a _ _ pc nonempty combine (halted_sequence _ _ _ hf)
    refine ⟨_,_,go,halt,by change 1+(2+1+u)≤_;omega,⟨binary,?_,fun _=>⟨i,ord⟩⟩,mem.trans dm,
      fun j safe h1 h2=>(idx j safe).trans (di j h1 h2),fun j safe=>(reg j safe).trans (congrFun dr j)⟩
    intro j;constructor
    · intro h
      have equal:j=i:=by simpa using covers j h
      subst j;exact ⟨flag.mpr h,ord⟩
    · intro h
      have q:f.indices 190566=j.val:=h.2
      have equal:i=j:=Fin.ext (ord.symm.trans q)
      rw [←equal];exact flag.mp h.1
end NLARootBatch.LocalTarget
end
