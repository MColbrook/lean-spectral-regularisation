module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedLabelReadWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
  NLARootBatch.PrecisionGroups NLAFastL1RecordMemory

def saveLabel : List Assignment := [.literal 171231 0,.add 171230 1 171231]
def bindHeader : List Assignment := [.add 178103 1 171231,.add 1 171230 171231,.add 0 178100 171231]
def headerTail := sequenceProgram (decodeField 2) (program bindHeader)
def savedHeader := sequenceProgram (program saveLabel) headerTail
def headerProgram := sequenceProgram (decodeField 1) savedHeader

/-- The two checked integer-word decodes give the original source label and
the actual prescribed bit count. The current target list and all memory are
preserved. The physical QR dimension is restored at register 0. -/
theorem sorted_header {n : ℕ} (levels : Fin n→ℕ) (a : MachineState) (pc : a.pc=0)
    (rows : ReadsRows a.memory (a.indices 114352) (sortedPrecisionRecords levels))
    (i : Fin n) (rank : a.indices 178101=i.val) (dim : a.indices 178100=n) :
    let label := (sortedPermutation levels i).val
    let bits := 2^orderedLevel levels i
    ∃ t f, execute headerProgram t a=some f ∧ Halted headerProgram f ∧
      f.indices 1=label ∧ f.indices 178103=bits ∧ f.indices 0=n ∧ f.memory=a.memory ∧
      (∀ j, 5 ≤ j → j≠171211 → j≠171212 → j≠171230 → j≠171231 → j≠178103 → f.indices j=a.indices j) ∧
      (∀ j, 4 ≤ j → f.registers j=a.registers j) ∧
      t≤41+11*(Nat.clog 2 (label+1)+Nat.clog 2 (bits+1)) := by
  intro label bits
  obtain ⟨first,second⟩:=sorted_label_and_bits levels a rows i rank
  obtain ⟨u,b,eu,hu,labelWord,bm,bi,br,uc⟩:=decode_field 1 label a pc first
  let c := run saveLabel {b with pc:=0}
  have save:=program_correct saveLabel {b with pc:=0} rfl
  have saved : c.indices 171230=label ∧ c.indices 171231=0 := by
    simp [c,saveLabel,run,applyAssignment,destination,value,labelWord]
  have cx (j : ℕ) (x : j≠171230) (y : j≠171231) : c.indices j=b.indices j := by
    simp [c,saveLabel,run,applyAssignment,destination,value,Function.update_apply,x,y]
  have cptr : c.indices 114352=a.indices 114352:=(cx _ (by decide) (by decide)).trans (bi _ (by decide) (by decide) (by decide))
  have cord : c.indices 178101=a.indices 178101:=(cx _ (by decide) (by decide)).trans (bi _ (by decide) (by decide) (by decide))
  have cm : c.memory=a.memory:=(run_memory _ _).trans bm
  have e2 : ({c with pc:=0}:MachineState).memory (c.indices 114352+3*c.indices 178101+2)=(bits:ℝ) := by
    change c.memory _=_
    rwa [cptr,cord,cm]
  obtain ⟨v,d,ev,hv,bitWord,dm,di,dr,vc⟩:=decode_field 2 bits {c with pc:=0} rfl e2
  let e := run bindHeader {d with pc:=0}
  have publish:=program_correct bindHeader {d with pc:=0} rfl
  have dx (j : ℕ) (pj : 5≤j) (x : j≠171211) (y : j≠171212) : d.indices j=c.indices j:=di j pj x y
  have dg : d.indices 171231=0:=(dx _ (by decide) (by decide) (by decide)).trans saved.2
  have dl : d.indices 171230=label:=(dx _ (by decide) (by decide) (by decide)).trans saved.1
  have dn : d.indices 178100=n:=(dx _ (by decide) (by decide) (by decide)).trans
    ((cx _ (by decide) (by decide)).trans ((bi _ (by decide) (by decide) (by decide)).trans dim))
  have post : e.indices 1=label ∧ e.indices 178103=bits ∧ e.indices 0=n := by
    simp [e,bindHeader,run,applyAssignment,destination,value,dg,dl,dn,bitWord]
  have evp:=execute_sequence _ _ _ _ _ _ _ ev hv publish.1
  have hvp:=halted_sequence (decodeField 2) (program bindHeader) _ publish.2.1
  have esp:=execute_sequence _ _ _ _ _ _ _ save.1 save.2.1 evp
  have hsp:=halted_sequence (program saveLabel) headerTail _ hvp
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ eu hu esp,halted_sequence _ _ _ hsp,
    post.1,post.2.1,post.2.2,(run_memory _ _).trans (dm.trans cm),?_,?_,?_⟩
  · intro j big x y h k dest
    change e.indices j=a.indices j
    have ee : e.indices j=d.indices j := by
      simp [e,bindHeader,run,applyAssignment,destination,value,Function.update_apply,dest,
        show j≠0 from by omega,show j≠1 from by omega]
    exact ee.trans ((dx j big x y).trans ((cx j h k).trans (bi j big x y)))
  · intro j big
    change e.registers j=a.registers j
    exact (congrFun (run_reals bindHeader {d with pc:=0}) j).trans ((dr j big).trans ((congrFun (run_reals saveLabel {b with pc:=0}) j).trans (br j big)))
  · change u+1+(2+1+(v+1+3))≤_
    omega

end NLARootBatch.ReferenceTransport
end
