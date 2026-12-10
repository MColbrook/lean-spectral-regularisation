module

public import SpectralRegularisation.Implementation.RootBatchReferenceTicketConsumerControlWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialReaderFrontierWork
public import SpectralRegularisation.Implementation.RootBatchReferenceActivePairHeadersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2100000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence NLANaturalIndexCode
def bindAtlasCoarse:List Assignment:=[.literal 192469 0,.add 192400 190345 192469,.add 192401 190521 192469,
  .add 192402 132701 192469,.add 192403 132810 192469,.add 192404 191000 192469]
def fetchAtlasCoarse(side:Bool):=sequenceProgram (fetchGramRecord side) (program bindAtlasCoarse)
def coarseFetchKeeps(q:ℕ):Prop:=132700≤q ∧ q∉liveCellFields.map Prod.snd ∧
  q∉[133005,190527,190528,190529,192469,192400,192401,192402,192403,192404]
instance(q:ℕ):Decidable (coarseFetchKeeps q):=inferInstanceAs (Decidable (_ ∧ _ ∧ _))
theorem bind_atlas_coarse(a:MachineState):
    let f:=run bindAtlasCoarse a
    f.indices 192400=a.indices 190345 ∧ f.indices 192401=a.indices 190521 ∧ f.indices 192402=a.indices 132701 ∧
      f.indices 192403=a.indices 132810 ∧ f.indices 192404=a.indices 191000 ∧
      ∀j,j∉[192469,192400,192401,192402,192403,192404]→f.indices j=a.indices j:=by
  intro f;refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>first |(intro j out;simp at out;simp [f,bindAtlasCoarse,run,applyAssignment,value,destination,Function.update_apply,out])|
    simp [f,bindAtlasCoarse,run,applyAssignment,value,destination]
theorem fetch_atlas_coarse {n d p floor top h:ℕ}(side:Bool)(x:Fin (n-d)→ℂ)(i:Fin (n-d))(R:ℕ→ℕ→ℂ)(a:MachineState)(pc:a.pc=0)
    (w:PublishedWindow p floor (recordOf side a) top x h i R a.memory)(lev:a.indices 190345=h)(rank:a.indices 190521=i.val):
    ∃t f,execute (fetchAtlasCoarse side) t a=some f ∧ Halted (fetchAtlasCoarse side) f ∧ t≤99*Nat.clog 2 (top+1)+172 ∧
      f.indices 192400=h ∧ f.indices 192401=i.val ∧ f.indices 192402=w.cols.length ∧ f.indices 192403=w.rows.length ∧
      f.indices 192404=w.invPtr ∧ f.indices 190480=w.rowPtr ∧ f.memory=a.memory ∧ f.indices 31=a.indices 31 ∧
      (∀j,coarseFetchKeeps j → f.indices j=a.indices j) ∧ ∀ j,132700≤j → j≠132817 → f.registers j=a.registers j:=by
  let q:=savedGramNumber w.rowPtr w.rows.length w.colPtr w.cols.length w.invPtr w.cp w.bp
  obtain ⟨t,b,go,hb,price,nums,_,mem,front,ix,re⟩:=fetch_gram_record side a pc q w.packed.fields
  let b0:MachineState:={b with pc:=0}
  obtain ⟨args,done,_⟩:=program_correct bindAtlasCoarse b0 rfl
  obtain ⟨hh,jj,cc,rr,inv,idx⟩:=bind_atlas_coarse b0
  have paid:=bounded_field_clock liveCellFields q top (spatial_record_field_bound w.packed (by have:=w.invEnd;omega))
  change _≤9*(11*Nat.clog 2 (top+1)+17) at paid
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hb args,halted_sequence _ _ _ done,?_,
    hh.trans ((ix _ (by decide) (by decide) (by decide)).trans lev),jj.trans ((ix _ (by decide) (by decide) (by decide)).trans rank),
    cc.trans (nums (3,132701) (by decide)),rr.trans (nums (1,132810) (by decide)),inv.trans (nums (11,191000) (by decide)),
    (idx _ (by decide)).trans (nums (0,190480) (by decide)),(run_memory bindAtlasCoarse b0).trans mem,(idx _ (by decide)).trans front,?_,?_⟩
  · change t+1+6≤_;omega
  · intro j keep;obtain ⟨lo,external,rest⟩:=keep
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at rest
    exact (idx j (by simp;tauto)).trans (ix j lo external (by simp;tauto))
  · intro j lo off;exact (congrFun (run_reals bindAtlasCoarse b0) j).trans (re j lo off)
end NLARootBatch.MomentGeometry
end
