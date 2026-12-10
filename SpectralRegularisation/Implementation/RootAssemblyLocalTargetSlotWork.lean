module

public import SpectralRegularisation.Implementation.RootBatchReferenceMaskedAtlasEntryWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialPricedScanWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 19000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootBatch.MomentGeometry
def slotHeader:List Assignment:=[.literal 193156 0,
  .sub 191620 193146 193152,.sub 191621 193147 193153,
  .add 191622 193150 193156,.add 191623 193151 193156,
  .add 191624 193148 193152,.add 191625 193149 193153,
  .add 193154 193142 193152,.mul 193154 193154 193141,.add 193155 193143 193153,
  .add 193154 193154 193155,.add 193154 193154 193154,.add 191626 193140 193154,.literal 191628 0]
def entryDestination(a:MachineState):ℕ:=a.indices 193140+2*((a.indices 193142+a.indices 193152)*a.indices 193141+(a.indices 193143+a.indices 193153))
def slotAddress(side reverse:Bool)(a:MachineState):ℕ:=
  let i:=a.indices 193148+a.indices 193152
  let j:=a.indices 193149+a.indices 193153
  a.indices (atlasBasePort side)+2*((if reverse then j else i)*a.indices (atlasStridePort side)+(if reverse then i else j))
def sourceEntry(side:Bool)(a:MachineState):ℂ:=
  if a.indices 193152<a.indices 193146 ∧ a.indices 193153<a.indices 193147 then
    if a.indices 193150<a.indices 193151 then star (NLAPolynomialDegree.readComplex a.memory (slotAddress side true a) 0)
    else NLAPolynomialDegree.readComplex a.memory (slotAddress side false a) 0
  else 0
theorem slot_setup(a:MachineState):
    let f:=run slotHeader a
    (0<f.indices 191620 ↔ a.indices 193152<a.indices 193146) ∧
    (0<f.indices 191621 ↔ a.indices 193153<a.indices 193147) ∧
    f.indices 191622=a.indices 193150 ∧ f.indices 191623=a.indices 193151 ∧
    f.indices 191624=a.indices 193148+a.indices 193152 ∧ f.indices 191625=a.indices 193149+a.indices 193153 ∧
    f.indices 191626=entryDestination a ∧ f.indices 191628=0:=by
  simp [slotHeader,run,applyAssignment,destination,value,Function.update,entryDestination,two_mul]
def slotIKept (q:ℕ):Prop:=q∉[191620,191621,191622,191623,191624,191625,191626,191628,
  191631,191632,191633,191634,191635,193154,193155,193156]
instance(q:ℕ):Decidable (slotIKept q):=inferInstanceAs (Decidable (_∉_))
def localSlot(side:Bool):=NLABalancedRecoveryStageSequence.sequenceProgram (program slotHeader) (maskedAtlasEntry side)
theorem local_slot(side:Bool)(a:MachineState)(pc:a.pc=0):
    ∃ t f, execute (localSlot side) t a=some f ∧ Halted (localSlot side) f ∧ t≤32 ∧
      NLAPolynomialDegree.readComplex f.memory (entryDestination a) 0=sourceEntry side a ∧
      (∀ z,z≠entryDestination a → z≠entryDestination a+1 → f.memory z=a.memory z) ∧
      (∀ i,slotIKept i → f.indices i=a.indices i) ∧
      ∀ i,i∉[191630,191631,191632] → f.registers i=a.registers i:=by
  let b:=run slotHeader a
  let c:MachineState:={b with pc:=0}
  have cm:c.memory=a.memory:=run_memory _ _
  have nk(i:ℕ)(hi:slotIKept i):c.indices i=a.indices i:=by
    change (run slotHeader a).indices i=a.indices i
    apply run_index_outside
    simp [slotHeader,destination];simp only [slotIKept,List.mem_cons,List.not_mem_nil,or_false,not_or] at hi;omega
  obtain ⟨ei,ej,levI,levJ,idI,idJ,target,zero⟩:=slot_setup a
  obtain ⟨t,f,ex,hf,fee,val,frame⟩:=masked_atlas_entry side c rfl zero
  have addr(rev:Bool):localAtlasAddress side rev c=slotAddress side rev a:=by
    cases rev <;> simp only [localAtlasAddress,slotAddress,Bool.false_eq_true,ite_false,ite_true] <;>
      rw [show c.indices 191624=_ from idI,show c.indices 191625=_ from idJ,nk _ (by cases side <;> decide),nk _ (by cases side <;> decide)]
  have vk:orientedAtlasValue side c=(if a.indices 193150<a.indices 193151 then
    star (NLAPolynomialDegree.readComplex a.memory (slotAddress side true a) 0) else
    NLAPolynomialDegree.readComplex a.memory (slotAddress side false a) 0):=by
    unfold orientedAtlasValue;rw [show c.indices 191622=_ from levI,show c.indices 191623=_ from levJ,addr,addr,cm]
  obtain ⟨go,h0,_⟩:=program_correct slotHeader a pc
  refine ⟨_,_,NLABalancedRecoveryStageSequence.execute_sequence _ _ _ _ _ _ _ go h0 ex,
    NLABalancedRecoveryStageSequence.halted_sequence _ _ _ hf,?_,?_,?_,?_,?_⟩
  · change 14+1+t≤32;omega
  · change NLAPolynomialDegree.readComplex f.memory (entryDestination a) 0=sourceEntry side a
    rw [←target];change NLAPolynomialDegree.readComplex f.memory (c.indices 191626) 0=_
    have same : (0<c.indices 191620 ∧ 0<c.indices 191621) ↔
        (a.indices 193152<a.indices 193146 ∧ a.indices 193153<a.indices 193147) := and_congr ei ej
    rw [val,vk];unfold sourceEntry
    by_cases enabled:0<c.indices 191620 ∧ 0<c.indices 191621
    · have h':=same.mp enabled
      simp only [enabled,h',ite_true]
    · have h':=mt same.mpr enabled
      simp only [enabled,h',ite_false]
  · intro z h1 h2;exact (frame.memory z (by change z≠b.indices 191626;rw [target];exact h1)
      (by change z≠b.indices 191626+1;rw [target];exact h2)).trans (congrFun cm z)
  · intro i h;exact (frame.ix i (by simp only [slotIKept,List.mem_cons,List.not_mem_nil,or_false,not_or] at h ⊢;tauto)).trans (nk i h)
  · intro i h;exact (frame.reals i h).trans (congrFun (run_reals slotHeader a) i)
end NLARootBatch.LocalTarget
end
