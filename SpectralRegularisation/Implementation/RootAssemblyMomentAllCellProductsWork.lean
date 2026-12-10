module

public import SpectralRegularisation.Implementation.RootAssemblyMomentProductColumnStepWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialPricedScanWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.MomentGeometry NLARootBatch.Packed
open scoped BigOperators
def cellProducts (side:Bool):=sequenceProgram (program zeroProductColumn) (Scan.code 191112 192205 (cachedProductColumn side))
theorem run_cell_products {n d p floor base feat h q levels:ℕ}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}
    (side:Bool)(j:Fin (n-d))(a:MachineState)(pc:a.pc=0)(w:PublishedWindow p floor (recordOf side a) (a.indices 31) x h j R a.memory)
    (loc:ProductLayout base feat (n-d) q levels a)(hl:h<levels)(lev:a.indices 190345=h)(rank:a.indices 190521=j.val)
    (bits:a.indices 187463=momentPackingBits n p)(mesh:a.registers 187464=groupMesh (momentPackingBits n p))
    (shift:a.registers 187465=(groupMantissa (momentPackingBits n p):ℝ))(radix:a.registers 187466=((2^(26*momentPackingBits n p):ℕ):ℝ))
    (live:fSlot feat (n-d) q h j.val+2*(w.cols.length*q)≤a.indices 31)
    (F:ℕ→ℕ→ℂ)(input:∀beta,beta<q → ∀i,i<w.cols.length → NLAPolynomialDegree.readComplex a.memory (fSlot feat (n-d) q h j.val) (i*q+beta)=F beta i)
    (bound:∀beta,beta<q → ∀i,i<w.cols.length → ‖F beta i‖≤2)
    (fresh:a.indices 31≤productSlotAddress base (n-d) q h j.val 0):
    ∃ t f,execute (cellProducts side) t a=some f ∧ Halted (cellProducts side) f ∧
      t≤q*(columnLoopBill (n-d) q levels base w.rows.length w.cols.length (momentPackingBits n p)+2)+3 ∧
      ProductColumnPrefix p floor (recordOf side a) base q h j a w F q f:=by
  let g:=run zeroProductColumn a
  let I:=ProductColumnPrefix p floor (recordOf side a) base q h j a w F
  let cost:=columnLoopBill (n-d) q levels base w.rows.length w.cols.length (momentPackingBits n p)
  obtain ⟨zero,hg,_⟩:=program_correct zeroProductColumn a pc
  have idx(i:ℕ)(hi:i≠191112):g.indices i=a.indices i:=by simp [g,zeroProductColumn,run,applyAssignment,destination,value,Function.update_apply,hi]
  have init:I 0 g:=by
    refine ⟨?_,(idx _ (by decide)).trans loc.width,(idx 31 (by decide)).symm ▸ fresh,(idx 31 (by decide)).ge,
      fun i _=>congrFun (run_memory _ _) i,fun i _ _ _ no=>idx i no,fun i _=>congrFun (run_reals _ _) i,?_⟩
    · simp [g,zeroProductColumn,run,applyAssignment,destination,value]
    · refine ⟨?_,?_⟩ <;>intro beta impossible <;>omega
  have pass(m:ℕ)(s:MachineState)(less:m<q)(hist:I m s)(_n:s.indices 191112=m)(_t:s.indices 192205=q):
      ∃ t f,execute (cachedProductColumn side) t {s with pc:=0}=some f ∧ Halted (cachedProductColumn side) f ∧
        t≤cost ∧ I (m+1) f ∧ f.indices 191112=m+1 ∧ f.indices 192205=q:=by
    obtain ⟨t,f,ex,hh,fee,updated⟩:=step_product_column side j a w loc hl lev rank bits mesh shift radix live F input bound m s less hist
    exact ⟨t,f,ex,hh,fee,updated,updated.count,updated.total⟩
  obtain ⟨t,f,go,hf,price,last,_,_⟩:=scan_by_local_price 191112 192205 q (cachedProductColumn side) I (fun _=>cost)
    pass g init init.count init.total
  let result:=relocateState (program zeroProductColumn).length {f with pc:=Scan.finish (cachedProductColumn side)}
  have final:I q result:=⟨last.count,last.total,last.pointer,last.grown,last.original,last.idx,last.reg,
    ⟨last.done.values,last.done.live⟩⟩
  refine ⟨_,result,execute_sequence _ _ _ _ _ _ _ zero hg go,halted_sequence _ _ _ hf,?_,final⟩
  · have upper:t≤q*(cost+2)+1:=by simpa using price
    change 1+1+t≤q*(cost+2)+3;omega
end NLARootBatch.MomentConstruction
end
