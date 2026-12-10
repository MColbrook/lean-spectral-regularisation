module

public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialDirectoryWordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootBatch.Packed NLABalancedRecoveryStageSequence
def storeGramRecord (side:Bool):=sequenceProgram (program (routeCellRecord side))
  (sequenceProgram (storeNatFields gramRecordFields) (storeRealField 8 132817))
def gramRecordValue (a:MachineState)(x:ℕ×ℕ):ℕ:=a.indices x.2

theorem store_gram_record (side:Bool)(a:MachineState)(pc:a.pc=0):
    let ptr:=recordOf side a
    ∃ f,execute (storeGramRecord side) 78 a=some f ∧ Halted (storeGramRecord side) f ∧
      (∀x∈gramRecordFields,f.memory (ptr+x.1)=(gramRecordValue a x:ℝ)) ∧
      f.memory (ptr+8)=a.registers 132817 ∧
      (∀ x,x<ptr ∨ ptr+12≤x → f.memory x=a.memory x) ∧ f.indices 31=a.indices 31 ∧
      (∀ i,132700≤ i → i∉[133005,190527,190528,190529] → f.indices i=a.indices i) ∧
      (∀ i,132700≤ i → f.registers i=a.registers i):=by
  intro ptr
  obtain ⟨route,hr,addr,zero,mem,regs,keep⟩:=route_cell_record side a pc
  let a0:MachineState:={run (routeCellRecord side) a with pc:=0}
  obtain ⟨b,wn,hn,nwords,old,ix,re,top⟩:=store_natural_directory gramRecordFields a0 rfl (by decide +kernel) (by decide +kernel)
  let b0:MachineState:={b with pc:=0}
  obtain ⟨f,wr,hh,w8,other,ixf,rf,ft⟩:=store_real_field b0 rfl 8 132817
  have ptr0:a0.indices 133005=ptr:=addr
  have ptr1:b0.indices 133005=ptr:=(ix _ (by decide)).trans addr
  have enc:∀ x∈gramRecordFields,a0.indices x.2=gramRecordValue a x:=by
    intro x hx
    have classified:∀x∈gramRecordFields,x.2∉[133005,190527,190528,190529]:=by decide +kernel
    exact keep _ (classified _ hx)
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ route hr (execute_sequence _ _ _ _ _ _ _ wn hn wr),
    halted_sequence _ _ _ (halted_sequence _ _ _ hh),?_,?_,?_,ft.trans (top.trans (keep 31 (by decide))),?_,?_⟩
  · intro x hx
    have disjoint:∀x∈gramRecordFields,x.1≠8:=by decide +kernel
    have v:=nwords x hx;rw [ptr0,enc x hx] at v
    exact (other _ (by rw [ptr1];have:=disjoint x hx;omega)).trans v
  · rw [ptr1] at w8;exact w8.trans ((re _ (by decide)).trans (congrFun regs _))
  · intro x outside
    have same:=other x (by rw [ptr1];omega)
    apply same.trans
    apply (old x ?_).trans (congrFun mem x)
    intro y hy;rw [ptr0]
    have lim:∀y∈gramRecordFields,y.1<12:=by decide +kernel
    have z:=lim y hy;omega
  · intro i hi no;exact (ixf i hi).trans ((ix i hi).trans (keep _ no))
  · intro i hi;exact (congrFun rf i).trans ((re i hi).trans (congrFun regs i))
end NLARootBatch.MomentConstruction
end
