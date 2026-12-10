module

public import SpectralRegularisation.Implementation.RootAssemblyMomentProductColumnHistoryWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentProductAtAddressedWindowWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.MomentGeometry NLANaturalIndexCode NLARootBatch.Packed
open scoped BigOperators
def columnLoopBill(k q levels base rows cols b:ℕ):ℕ:=99*Nat.clog 2 (productSlabEnd base k q levels+1)+193+productBill rows cols b

theorem step_product_column {n d p floor base feat h q levels:ℕ}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}
    (side:Bool)(j:Fin (n-d))(a:MachineState)(w:PublishedWindow p floor (recordOf side a) (a.indices 31) x h j R a.memory)
    (loc:ProductLayout base feat (n-d) q levels a)(hl:h<levels)(lev:a.indices 190345=h)(rank:a.indices 190521=j.val)
    (bits:a.indices 187463=momentPackingBits n p)(mesh:a.registers 187464=groupMesh (momentPackingBits n p))
    (shift:a.registers 187465=(groupMantissa (momentPackingBits n p):ℝ))(radix:a.registers 187466=((2^(26*momentPackingBits n p):ℕ):ℝ))
    (live:fSlot feat (n-d) q h j.val+2*(w.cols.length*q)≤a.indices 31)
    (F:ℕ→ℕ→ℂ)(input:∀beta,beta<q → ∀i,i<w.cols.length → NLAPolynomialDegree.readComplex a.memory (fSlot feat (n-d) q h j.val) (i*q+beta)=F beta i)
    (bound:∀beta,beta<q → ∀i,i<w.cols.length → ‖F beta i‖≤2)
    (beta:ℕ)(s:MachineState)(valid:beta<q)
    (hist:ProductColumnPrefix p floor (recordOf side a) base q h j a w F beta s):
    ∃t f,execute (cachedProductColumn side) t {s with pc:=0}=some f ∧ Halted (cachedProductColumn side) f ∧
      t≤columnLoopBill (n-d) q levels base w.rows.length w.cols.length (momentPackingBits n p) ∧
      ProductColumnPrefix p floor (recordOf side a) base q h j a w F (beta+1) f:=by
  let s0:MachineState:={s with pc:=0}
  have keep (i:ℕ)(ok:i∈productControlPorts)(u:i≠191110)(v:i≠191111)(z:i≠191112):s0.indices i=a.indices i:=hist.idx i ok u v z
  have record_eq:recordOf side s0=recordOf side a:=by
    unfold recordOf
    rw [keep (gramDirectoryPort side) (by cases side <;>decide) (by cases side <;>decide) (by cases side <;>decide) (by cases side <;>decide),
      keep 190345 (by decide) (by decide) (by decide) (by decide),keep 190522 (by decide) (by decide) (by decide) (by decide),
      keep 190521 (by decide) (by decide) (by decide) (by decide)]
  have floorRoom:floor≤a.indices 31:=w.invLow.trans ((Nat.le_add_right _ _).trans w.invEnd)
  let ws:PublishedWindow p floor (recordOf side a) (s0.indices 31) x h j R s0.memory:=
    w.change_memory hist.grown (fun i hi=>hist.original _ (by have:=w.packed.record;omega)) (fun z _ hi=>hist.original _ hi)
  have source:∀i,i<w.cols.length → NLAPolynomialDegree.readComplex s0.memory (fSlot feat (n-d) q h j.val) (i*q+beta)=F beta i:=by
    intro i hi
    have prod:=Nat.mul_le_mul_right q hi;rw [Nat.succ_mul] at prod
    apply Eq.trans _ (input beta valid i hi)
    apply NLARootBatch.ReferenceTransport.pair_preserved <;>apply hist.original <;>omega
  obtain ⟨u,g,body,hg,price,out,top,vals,old,ix,rr⟩:=product_from_addressed_window side j s0 rfl ws record_eq (momentPackingBits n p) rfl
    ((keep _ (by decide) (by decide) (by decide) (by decide)).trans bits)
    ((hist.reg _ (by decide)).trans mesh) ((hist.reg _ (by decide)).trans shift) ((hist.reg _ (by decide)).trans radix)
    ((keep _ (by decide) (by decide) (by decide) (by decide)).trans loc.start)
    ((keep _ (by decide) (by decide) (by decide) (by decide)).trans loc.stride)
    ((keep _ (by decide) (by decide) (by decide) (by decide)).trans loc.dim) hist.total
    ((keep _ (by decide) (by decide) (by decide) (by decide)).trans lev)
    ((keep _ (by decide) (by decide) (by decide) (by decide)).trans rank) hist.count
    ((keep _ (by decide) (by decide) (by decide) (by decide)).trans loc.Fstart)
    ((keep _ (by decide) (by decide) (by decide) (by decide)).trans loc.Fwidth)
    valid (live.trans hist.grown) hist.pointer (F beta) source (bound beta valid)
  let g0:MachineState:={g with pc:=0}
  let f:=relocateState (singleCachedProduct side).length (run bumpProductColumn g0)
  obtain ⟨inc,hf,next,mem,re,ki⟩:=bump_product_column g0 rfl
  let B:=productSlotAddress base (n-d) q h j.val beta
  have trunk:f.indices 31=B+2*q+6*w.cols.length+6*w.rows.length:=(ki 31 (by decide) (by decide)).trans top
  have grow:s.indices 31≤f.indices 31:=by rw [trunk];have v:s.indices 31≤B:=hist.pointer;omega
  have safe:∀z,z<s.indices 31 → f.memory z=s.memory z:=fun z hi=>(congrFun mem z).trans (old z (hi.trans_le hist.pointer))
  have rows:=ordinal_width_bound w.rows w.uniqueR
  have cols:=ordinal_width_bound w.cols w.uniqueC
  have room:=product_slot_below_end (base:=base) hl j.isLt valid
  have hmax:s.indices 31≤productSlabEnd base (n-d) q levels:=hist.pointer.trans ((Nat.le_add_right _ _).trans room)
  have log:=Nat.clog_mono_right 2 (Nat.add_le_add_right hmax 1)
  refine ⟨_,f,execute_sequence _ _ _ _ _ _ _ body hg inc,halted_sequence _ _ _ hf,?_,?_⟩
  · change u+1+2≤columnLoopBill _ _ _ _ _ _ _
    change u≤99*Nat.clog 2 (s.indices 31+1)+190+productBill w.rows.length w.cols.length (momentPackingBits n p) at price
    unfold columnLoopBill;omega
  · refine ⟨?_,?_,?_,hist.grown.trans grow,?_,?_,?_,?_⟩
    · have two:g0.indices 191112=beta:=(ix 191112 (by decide) (by decide) (by decide)).trans hist.count
      exact next.trans (congrArg (·+1) two)
    · exact (ki 192205 (by decide) (by decide)).trans ((ix _ (by decide) (by decide) (by decide)).trans hist.total)
    · rw [slot_next_column,trunk]
      have fit:=product_actual_fits (q:=q) rows cols
      dsimp only [B];omega
    · intro z lo;exact (safe _ (lo.trans_le hist.grown)).trans (hist.original _ lo)
    · intro i hi v1 v2 v3
      have untouched:∀i∈productControlPorts,i≠192209:=by decide +kernel
      exact (ki i v3 (untouched i hi)).trans ((ix i hi v1 v2).trans (hist.idx i hi v1 v2 v3))
    · intro i hi;exact (congrFun re _).trans ((rr i hi).trans (hist.reg i hi))
    · apply hist.done.append grow safe
      · intro i hi;change ‖NLAPolynomialDegree.readComplex (run bumpProductColumn g0).memory _ i-_‖≤_
        rw [mem];exact vals i hi
      · change slotOutput base (n-d) q h j.val beta w.rows.length w.cols.length+2*w.rows.length≤f.indices 31
        rw [trunk];exact product_stored_live
end NLARootBatch.MomentConstruction
end
