module

public import SpectralRegularisation.Implementation.RootBatchNominalLedgerAllRowsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Log.Nominal
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
def layoutOf (n k G F:ℕ)(used:recordBase n G (k+1)≤F):Layout:=
  ⟨n,k,recordBase n G 1,F,F+2*(n*k),by simpa only [record_shift] using used,le_rfl⟩
def allocation : List Assignment:=[
  .literal 187708 0,.literal 187707 1,.literal 187711 2,.literal 187712 4,.literal 187713 6,
  .add 187700 130800 187708,.add 187701 130802 187708,.literal 187705 0,
  .mul 187709 187713 187700,.add 187709 187709 187711,.add 187702 131202 187709,
  .mul 187710 187712 187700,.add 187710 187710 187711,
  .add 187703 31 187708,.mul 187714 187700 187701,.mul 187714 187711 187714,
  .add 187704 187703 187714,.add 31 187704 187714]
def packNominal:=sequenceProgram (program allocation) allRows
def nominalBank (n k G:ℕ)(mem:ℕ→ℝ):Fin k→Term n:=fun i=>storedTerm n (recordBase n (recordBase n G 1) i.val) mem
theorem form_nominal_arrays {n k G:ℕ}(a:MachineState)(pc:a.pc=0)(dim:a.indices 130800=n)
    (count:a.indices 130802=k)(bank:a.indices 131202=G)(live:recordBase n G (k+1)≤a.indices 31):
    ∃ t f,execute packNominal t a=some f ∧ Halted packNominal f ∧ t≤k*(30*n+5)+20 ∧
      f.indices 187703=a.indices 31 ∧ f.indices 187704=a.indices 31+2*(n*k) ∧ f.indices 31=a.indices 31+4*(n*k) ∧
      (∀ i:Fin n,∀ j:Fin k,NLAPolynomialDegree.readComplex f.memory (f.indices 187703) (i.val*k+j.val)=weightedRecordedLeft (nominalBank n k G a.memory) i j) ∧
      (∀ j:Fin k,∀ i:Fin n,NLAPolynomialDegree.readComplex f.memory (f.indices 187704) (j.val*n+i.val)=recordedRightMatrix (nominalBank n k G a.memory) j i) ∧
      (∀ x,x < a.indices 31 ∨ a.indices 31+4*(n*k)≤x → f.memory x=a.memory x) ∧
      (∀ x,x≠31 → (x < 187700 ∨ 187728 < x) → f.indices x=a.indices x) ∧
      ∀ x,(x < 187721 ∨ 187727 < x) → f.registers x=a.registers x:=by
  let z:=layoutOf n k G (a.indices 31) live
  let c:MachineState:={run allocation a with pc:=0}
  have cm:c.memory=a.memory:=run_memory _ _
  have ct:c.registers=a.registers:=run_reals _ _
  have settings:Ports z c ∧ c.indices 187705=0 ∧ c.indices 31=a.indices 31+4*(n*k):=by
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;> simp [c,allocation,run,applyAssignment,destination,value,z,layoutOf,recordBase,dim,count,bank] <;> ring
  obtain ⟨t,f,go,hf,cap,done,ix,re⟩:=pack_all_rows z c rfl settings.1 settings.2.1
  obtain ⟨start,hb,_⟩:=program_correct allocation a pc
  have left:f.indices 187703=a.indices 31:=(ix _ (by decide)).trans settings.1.left
  have right:f.indices 187704=a.indices 31+2*(n*k):=(ix _ (by decide)).trans settings.1.right
  have both(j:Fin k)(i:Fin n):=done.words j i (Or.inl j.isLt)
  refine ⟨_,_,execute_sequence _ _ _ _ _ 18 _ start hb go,halted_sequence _ _ _ hf,?_,left,right,
    (ix _ (by decide)).trans settings.2.2,?_,?_,?_,?_,?_⟩
  · change t≤k*(30*n+5)+1 at cap;omega
  · intro i j;have w:=(both j i).1
    change NLAPolynomialDegree.readComplex f.memory (f.indices 187703) _=_
    rw [left];simpa [z,layoutOf,Layout.leftAt,Layout.value,weightedRecordedLeft,nominalBank,NLAPolynomialDegree.readComplex,cm] using w
  · intro j i;have w:=(both j i).2
    change NLAPolynomialDegree.readComplex f.memory (f.indices 187704) _=_
    rw [right];simpa [z,layoutOf,Layout.rightAt,Layout.value,recordedRightMatrix,nominalBank,NLAPolynomialDegree.readComplex,cm] using w
  · intro x hx
    apply (done.old x _).trans (congrFun cm x)
    change x < a.indices 31 ∨ a.indices 31+2*(n*k)+2*(k*n)≤x
    rw [Nat.mul_comm k n];omega
  · intro x nt hx
    apply (ix x (by simp only [outerKept,innerKept];omega)).trans
    change (run allocation a).indices x=a.indices x
    apply run_index_outside;simp [allocation,destination];omega
  · intro x hx;exact (re x hx).trans (congrFun ct x)
end NLARootBatch.Log.Nominal
end
